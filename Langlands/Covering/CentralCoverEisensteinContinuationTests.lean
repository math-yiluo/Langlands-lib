import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy
import Langlands.Covering.CentralCoverCuspidalTestEvaluation
import Langlands.Covering.CentralCoverRelativeCuspidalConstantTerm

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) {n : ℕ}
  (E' : (Fin n → ℂ) → E → ℂ)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.affineU StandardParabolicFamily.closedU StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "qL[" J "]" => (fam.l J ≫ fam.p J)
local notation "iL[" J "]" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F (fam.M J) G qL[J])
local notation "EL[" J "]" => CoverPullback π iL[J]
local notation "πL[" J "]" => coverPullbackProjection π iL[J]
local notation "σL[" J "]" => coverPullbackRationalLift qL[J] hσ
local notation "μL[" J "]" => coverNormOneQuotientMeasure (coverPullback qL[J] hπ) (isRationalLift_coverPullback qL[J] hσ)
local notation "test[" J "]" => coverLeviTestPairing fam J hπ hσ
local notation "V[" R "," L "]" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "val[" R "," L "]" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
local notation "Auto" => IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range Kinf rho

/-- The local Fréchet presentations give one open dense domain on which the
point evaluations and all cuspidal constant-term pairings are meromorphic. -/
def CoverEisensteinContinuationTestsStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  (∀ s₀ : Fin n → ℂ, ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
    ∃ (R : ℝ) (L : Subgroup E) (f : W → V[R,L]) (D : Set W),
      IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D ∧
      ∀ s ∈ D, val[R,L] (f s) = E' s ∧ Auto (E' s)) →
  ∃ D : Set (Fin n → ℂ), IsOpen D ∧ Dense D ∧
    (∀ e, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => E' s e) D) ∧
    (∀ s ∈ D, Auto (E' s)) ∧
    ∀ (J : Idx) (H : Subgroup (InfiniteAdelicGroupPoints F (fam.M J))), CompactIwasawa.IsMaximalCompact H →
      ∀ ψ : EL[J] → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
        (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J))
        πL[J] (σL[J]).range H (rho.restrict qL[J]) ψ → IsCoverCuspidal πL[J] σL[J] ψ →
      ∀ e : E, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => test[J] ψ (j.constantTerm J (E' s)) e) D ∧
        ∀ s ∈ D, Integrable (coverLeviTestIntegrand fam J hσ ψ e (j.constantTerm J (E' s))) μL[J]

set_option maxHeartbeats 1300000 in
theorem coverEisensteinContinuationTests :
    CoverEisensteinContinuationTestsStatement j hπ hσ rho hN hrho hsmooth hcalc Kinf E' := by
  intro hlocal
  classical
  choose W hW R L f D hf hE using hlocal
  let U : Set (Fin n → ℂ) := ⋃ s₀, Subtype.val '' D s₀
  have hcover (s : Fin n → ℂ) : ∃ i, s ∈ W i := ⟨s, hW s⟩
  have hm (g : E) : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (fun s => E' s g) U := by
    refine isMeromorphicOn_of_openCover W D hcover ?_
    intro i
    let ev := UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho (R i) (L i) g
    exact ((hf i).comp_continuousLinearMap ev).congr_domain fun s hs =>
      (congrFun (hE i s hs).1 g).symm
  refine ⟨U, (hm 1).1, (hm 1).2.1, hm, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hs
    exact (hE i t ht).2
  · intro J H hH ψ hψ hCusp g
    choose T hT using fun i => coverCuspidalTestEvaluation_anyExponent hπ hσ
      (j.isLift_representedRadicalLift J) rho hN hrho hsmooth hcalc (R i) (L i) H hH ψ hψ hCusp
    have hTest (i : Fin n → ℂ) (s : W i) (hs : s ∈ D i) := hT i g (f i s)
    refine ⟨isMeromorphicOn_of_openCover W D hcover ?_, ?_⟩
    · intro i
      refine ((hf i).comp_continuousLinearMap (T i g)).congr_domain fun s hs => ?_
      have he := (hTest i s hs).2
      rw [j.coverSubgroupConstantTerm_representedRadicalLift, (hE i s hs).1] at he
      exact he.symm
    · intro s hs
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hs
      have he := (hTest i t ht).1
      rw [j.coverSubgroupConstantTerm_representedRadicalLift, (hE i t ht).1] at he
      exact he

end Langlands.Covering.CentralCover
