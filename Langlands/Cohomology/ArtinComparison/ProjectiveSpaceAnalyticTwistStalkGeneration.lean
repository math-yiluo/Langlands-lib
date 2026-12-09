import Langlands.Cohomology.ArtinComparison.ComplexAnalyticClosedGeneration
import Langlands.Cohomology.ArtinComparison.ComplexAnalyticStalkLifting
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticIncidence
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticNonunit
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticTransitionStalk
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCoherentQuotientReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticHigherVanishing

/-! # Eventual generation of analytic stalks by twisted global sections -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "𝒪[" n "]" => complexHolomorphicRings (P n)
local notation "St[" n ", " x "]" => SheafOfModules.stalkFunctor (𝒪[n]) x
local notation "H[" n ", " q "]" => complexAnalyticModuleCohomology (P n) q
local notation "Tw[" n ", " d "]" => complexProjectiveAnalyticTwist n d
local notation "T[" n ", " m "]" => complexProjectiveAnalyticTwistIteration n m

private theorem surjective_stalkMap_comp_iso {Y : Over (Spec (.of ℂ))}
    (x : complexPoints Y) {A B C : SheafOfModules.{0} (complexHolomorphicRings Y)}
    (p : A ⟶ B) (e : B ≅ C)
    (hp : Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings Y) x p).hom) :
    Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings Y) x (p ≫ e.hom)).hom := by
  let S := SheafOfModules.stalkFunctor (complexHolomorphicRings Y) x
  change Function.Surjective (S.map (p ≫ e.hom)).hom
  rw [Functor.map_comp, ModuleCat.hom_comp]
  exact ((ModuleCat.epi_iff_surjective (S.map e.hom)).1 inferInstance).comp hp

/-- At any point of complex projective space, every sufficiently large nonnegative twist of a
coherent holomorphic module is generated on its stalk by finitely many global sections.
The inputs are cohomology finiteness, coherence of the projective scalar units, and the
vanishing-germ comparison for closed immersions. -/
def ProjectiveSpaceAnalyticTwistStalkGenerationEventuallyStatement : Prop :=
  ProjectiveSpaceAnalyticCohomologyFiniteAllDegreesStatement →
  ProjectiveSpaceHolomorphicStructureCoherentStatement →
  ClosedImmersionVanishingGermsStatement →
  ∀ (n : ℕ) (F : SheafOfModules.{0} (𝒪[n])), F.IsCoherent →
    ∀ x : complexPoints (P n), ∀ᶠ m : ℕ in atTop,
      ∃ (r : ℕ) (p : SheafOfModules.free (R := 𝒪[n]) (Fin r) ⟶ Tw[n, (m : ℤ)].obj F),
        Function.Surjective (St[n, x].map p).hom

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
theorem projectiveSpaceAnalyticTwistStalkGenerationEventually :
    ProjectiveSpaceAnalyticTwistStalkGenerationEventuallyStatement := by
  intro hFinite hO hGerms n
  induction n with
  | zero =>
    intro F hF x
    refine Eventually.of_forall fun m => ?_
    let M := Tw[0, (m : ℤ)].obj F
    have hM := projectiveSpaceAnalyticTwistCoherence 0 m F hF
    obtain ⟨r, p, hp⟩ := projectiveSpaceAnalyticTwistStalkGeneration_zero M hM.isFiniteType x
    let e := complexProjectiveAnalyticTwistZeroIso 0 M
    exact ⟨r, p ≫ e.hom, surjective_stalkMap_comp_iso x p e hp⟩
  | succ n ih =>
    intro F hF x
    obtain ⟨c, k, hk, y, rfl⟩ := projectiveHyperplaneAnalyticIncidence n x
    let i := complexProjectiveHyperplane c k
    let x := complexPointMap i y
    let μ := complexProjectiveHyperplaneMultiplication c F
    let transition (m : ℕ) : T[n + 1, m].obj F ⟶ T[n + 1, m + 1].obj F :=
      T[n + 1, m].map μ
    obtain ⟨_, ⟨Q, hQ, ⟨eQ⟩⟩⟩ :=
      projectiveHyperplaneAnalyticCoherentKernelCokernel hGerms c k hk (hO n) F hF
    have hVanishing := projectiveHyperplaneAnalyticTransitionVanishing hGerms n 1 0 c k hk
      (hO n) (projectiveSpaceAnalyticHigherVanishing hFinite hO hGerms n) F hF
    have hFiniteTwists (m : ℕ) : Module.Finite ℂ (H[n + 1, 1].obj (T[n + 1, m].obj F) : Type) := by
      have := hFinite (n + 1) 1 (Tw[n + 1, (m : ℤ)].obj F)
        (projectiveSpaceAnalyticTwistCoherence (n + 1) m F hF)
      exact Module.Finite.equiv (H[n + 1, 1].mapIso
        (complexProjectiveAnalyticTwistIterationIso (n + 1) m F)).symm.toLinearEquiv
    have hSurj := complexAnalyticModuleCohomologyStabilization (P (n + 1))
      (fun m => T[n + 1, m].obj F) transition hFiniteTwists
      (hVanishing.mono fun _ hm => hm.1) (hVanishing.mono fun _ hm => hm.2)
    let frame := (nonempty_complexProjectiveAnalyticTwistStalkEquiv (n + 1) 1 x).some
    have hNonunit := projectiveHyperplaneAnalyticNonunit n c k hk y frame
    have hGeneration : ∀ᶠ m : ℕ in atTop,
        ∃ (r : ℕ) (p : SheafOfModules.free (R := 𝒪[n + 1]) (Fin r) ⟶
            Tw[n + 1, ((m + 1 : ℕ) : ℤ)].obj F),
          Function.Surjective (St[n + 1, x].map p).hom := by
      filter_upwards [hSurj, ih Q hQ y] with m hm hGen
      obtain ⟨r, g, hg⟩ := hGen
      obtain ⟨g', hg'⟩ := complexAnalyticClosedGeneration i y r g hg
      obtain ⟨_, ⟨eC⟩⟩ := projectiveSpaceAnalyticTwistIteration (n + 1) m μ
      let e := (complexProjectiveHyperplanePushforwardTwistIso c k m Q).symm ≪≫
        Tw[n + 1, (m : ℤ)].mapIso eQ ≪≫ eC.symm
      let j := complexProjectiveAnalyticTwistIterationIso (n + 1) (m + 1) F
      have hTwisted := projectiveSpaceAnalyticTwistCoherence (n + 1) (m + 1 : ℕ) F hF
      have hTarget : (T[n + 1, m + 1].obj F).IsFiniteType := by
        have := hTwisted.isFiniteType
        exact Stacks.SheafOfModules.isFiniteType_of_iso j.symm
      obtain ⟨p, _, hp⟩ := complexAnalyticStalkLifting (P (n + 1))
        (cokernel.π (transition m)) x r (g' ≫ e.hom) hTarget hm
        (surjective_stalkMap_comp_iso x g' e hg')
        ⟨_, hNonunit, projectiveHyperplaneAnalyticTransitionStalk n m c F x frame⟩
      exact ⟨r, p ≫ j.hom, surjective_stalkMap_comp_iso x p j hp⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hGeneration
    refine eventually_atTop.2 ⟨N + 1, fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ m => exact hN m (Nat.le_of_succ_le_succ hm)

/-- Eventual generation and compactness give the analytic quotient theorem under the three
analytic inputs. -/
theorem projectiveSpaceAnalyticCoherentQuotient_of_analyticInputs
    (hFinite : ProjectiveSpaceAnalyticCohomologyFiniteAllDegreesStatement)
    (hO : ProjectiveSpaceHolomorphicStructureCoherentStatement)
    (hGerms : ClosedImmersionVanishingGermsStatement) :
    ProjectiveSpaceAnalyticCoherentQuotientStatement := by
  apply projectiveSpaceAnalyticCoherentQuotientReduction
  apply projectiveSpaceAnalyticStalkGeneration_of_twists
  intro n F hF x
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (projectiveSpaceAnalyticTwistStalkGenerationEventually hFinite hO hGerms n F hF x)
  obtain ⟨r, p, hp⟩ := hm m le_rfl
  exact ⟨m, r, p, hp⟩

end Langlands.Cohomology.ArtinComparison
