import Langlands.Cohomology.ArtinComparison.ComplexAnalyticCohomologyEpi
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticLinear
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticTransitionVanishing
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneLinearPencil
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteAllDegrees
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticPencilMaps
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticVanishingZero
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceHolomorphicStructureCoherent
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Eventual positive-degree vanishing on complex projective space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "H[" n ", " q "]" => complexAnalyticModuleCohomology (P n) q
local notation "Tw[" n ", " d "]" => complexProjectiveAnalyticTwist n d
local notation "T[" n ", " m "]" => complexProjectiveAnalyticTwistIteration n m

/-- In every dimension, the twists of a coherent holomorphic module on complex projective
space have eventually vanishing cohomology in every fixed positive degree. The inputs are
finite-dimensionality of cohomology, coherence of the projective scalar units, and the
vanishing-germ comparison for closed immersions. -/
def ProjectiveSpaceAnalyticHigherVanishingStatement : Prop :=
  ProjectiveSpaceAnalyticCohomologyFiniteAllDegreesStatement →
  ProjectiveSpaceHolomorphicStructureCoherentStatement →
  ClosedImmersionVanishingGermsStatement →
  ∀ n : ℕ, ProjectiveSpaceAnalyticHigherVanishingAt n

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem projectiveSpaceAnalyticHigherVanishing : ProjectiveSpaceAnalyticHigherVanishingStatement := by
  intro hFinite hO hGerms n
  induction n with
  | zero =>
    intro q F _
    exact Eventually.of_forall fun m =>
      projectiveSpaceAnalyticVanishingZero q (Tw[0, (m : ℤ)].obj F)
  | succ n ih =>
    intro q F hF
    let H := H[n + 1, q + 1]
    let V (m : ℕ) := H.obj (T[n + 1, m].obj F)
    let transition (c : Fin (n + 2) → ℂ) (m : ℕ) : V m ⟶ V (m + 1) :=
      H.map (T[n + 1, m].map (complexProjectiveHyperplaneMultiplication c F))
    have hV (m : ℕ) : Module.Finite ℂ (V m) := by
      have := hFinite (n + 1) (q + 1) (Tw[n + 1, (m : ℤ)].obj F)
        (projectiveSpaceAnalyticTwistCoherence (n + 1) m F hF)
      exact Module.Finite.equiv
        (H.mapIso (complexProjectiveAnalyticTwistIterationIso (n + 1) m F)).symm.toLinearEquiv
    have hSurj (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (hk : c k ≠ 0) :
        ∀ᶠ m : ℕ in atTop, Function.Surjective (transition c m).hom := by
      filter_upwards [projectiveHyperplaneAnalyticTransitionVanishing hGerms n (q + 1) q
        c k hk (hO n) ih F hF] with m hm
      exact (ModuleCat.epi_iff_surjective (transition c m)).1
        (complexAnalyticCohomologyEpi (P (n + 1)) (q + 1) _ hm.1 hm.2)
    let s : Fin (n + 2) → ℂ := Pi.single 0 1
    let t : Fin (n + 2) → ℂ := Pi.single 1 1
    have hs : s 0 ≠ 0 := by simp [s]
    have ht (a : ℂ) : (t - a • s) 1 ≠ 0 := by
      simp [s, t, Fin.zero_ne_one'.symm]
    have hComm (m : ℕ) : transition s m ≫ transition t (m + 1) =
        transition t m ≫ transition s (m + 1) := by
      dsimp only [transition, complexProjectiveHyperplaneMultiplication]
      rw [← H.map_comp, ← H.map_comp]
      exact congrArg H.map (complexProjectiveAnalyticTwistIteration_section_comm (n + 1) m F
        (complexProjectiveHyperplaneSection s) (complexProjectiveHyperplaneSection t))
    have hDifference (a : ℂ) (m : ℕ) :
        transition (t - a • s) m = transition t m - a • transition s m := by
      dsimp only [transition, complexProjectiveHyperplaneMultiplication]
      rw [projectiveHyperplaneAnalyticLinear n s t a]
      exact projectiveSpaceAnalyticPencilMaps (n + 1) m (q + 1) F
        (complexProjectiveHyperplaneSection s) (complexProjectiveHyperplaneSection t) a
    have hPencil (a : ℂ) : ∀ᶠ m : ℕ in atTop,
        Function.Surjective ((transition t m).hom - a • (transition s m).hom) := by
      filter_upwards [hSurj (t - a • s) 1 (ht a)] with m hm
      simpa only [hDifference a m, ModuleCat.hom_sub, ModuleCat.hom_smul] using hm
    have hZero := projectiveHyperplaneLinearPencil ℂ V
      (fun m => (transition s m).hom) (fun m => (transition t m).hom) hV
      (fun m => by
        simpa only [ModuleCat.hom_comp] using
          congrArg (fun f : V m ⟶ V (m + 2) => f.hom) (hComm m))
      (hSurj s 0 hs) hPencil
    exact hZero.mono fun m hm => (ModuleCat.isZero_iff_subsingleton.mpr hm).of_iso
      (H.mapIso (complexProjectiveAnalyticTwistIterationIso (n + 1) m F).symm)

end Langlands.Cohomology.ArtinComparison
