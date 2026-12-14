import Langlands.BaseChange.Unitary.SimilitudeTensorBounds
import Langlands.BaseChange.Unitary.SimilitudeTensorRefinement
import Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance

/-! # Tensor assembly after choosing the components -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula Langlands.Hecke.TestFunction
open scoped CategoryTheory.MonObj CompactlySupported NumberField

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)}

local notation "V" => Langlands.Global.FinitePlace k
local notation "Gv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
local notation "Ai" => InfiniteAdelicGroupPoints k G
private local instance : MeasurableSpace Ai := borel _


/-- A tensor test at a refinement that preserves the measures. Only the retained
levels can change and the new levels are stable under the twist. -/
def SimilitudeRefinedTensor (U : SimilitudeTensorLevel k G S)
    (θ : ∀ v, Gv v →* Gv v) (a : C_c(Ai, ℂ)) (b : ∀ v, SchwartzBruhat (Gv v)) : Prop :=
  ∃ (J : ∀ v, OpenSubgroup (Gv v)) (hJ : ∀ v, J v ≤ U.level v) (he : ∀ v ∉ S, J v = U.level v),
    (∀ v, (J v).toSubgroup.map (θ v) = (J v).toSubgroup) ∧
      ∃ f : SimilitudeTensorTest k G (U.shrink J hJ he), f.arch = a ∧ f.atFinite = b

/-- Assemble the exact given components, with a choice of stable levels fixing them. -/
theorem similitudeRefinedTensor
    (U : SimilitudeTensorLevel k G S) (θ : ∀ v, Gv v →* Gv v)
    (a : C_c(Ai, ℂ)) (b : ∀ v, SchwartzBruhat (Gv v))
    (hc : ∀ v, Continuous (θ v)) (l : ℕ) (hl : 0 < l) (hp : ∀ v x, (θ v)^[l] x = x)
    (ht : ∀ v ∉ S, (U.level v).toSubgroup.map (θ v) = (U.level v).toSubgroup)
    (ha : ∃ (m : ℕ) (u w : Fin m → C_c(Ai, ℂ)),
      ∀ x, a x = ∑ s, ∫ y, u s y * w s (y⁻¹ * x) ∂U.infiniteMeasure)
    (hb : ∀ v ∉ S, ∀ z, b v z = (U.level v : Set (Gv v)).indicator (fun _ => (1 : ℂ)) z) :
    SimilitudeRefinedTensor U θ a b := by
  obtain ⟨J, hJ, he, hj, hFix⟩ := U.exists_fixed_refinement θ hc l hl hp ht b
  have hAll (v : V) (x y : J v) (z : Gv v) : b v (x * z * y) = b v z := by
    by_cases hv : v ∈ S
    · exact hFix v hv x y z
    · have eq : b v = subgroupIndicator (J v) ((U.shrink J hJ he).compactLevel v) := by
        ext t
        rw [subgroupIndicator_apply, hb v hv, he v hv]
      rw [eq]
      have hi := subgroupIndicator_mem (J v) ((U.shrink J hJ he).compactLevel v)
      exact (hi.2 y _).trans (hi.1 x z)
  have hAway (v : V) (hv : v ∉ S) (z : Gv v) : b v z = (J v : Set (Gv v)).indicator (fun _ => (1 : ℂ)) z := by
    rw [he v hv, hb v hv]
  exact ⟨J, hJ, he, hj, SimilitudeTensorTest.ofFactors (U.shrink J hJ he) a b hAll hAway ha,
    rfl, rfl⟩

open private coefficientTwist_iterate from Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance

/-- An automorphism with a positive period on the group scheme has the same
period on local points, so the assembly applies to its local actions. -/
theorem similitudeRefinedTensor_of_aut (U : SimilitudeTensorLevel k G S)
    (a : C_c(Ai, ℂ)) (b : ∀ v, SchwartzBruhat (Gv v))
    (τ : Aut G) (l : ℕ) (hl : 0 < l) (hp : τ ^ l = 1)
    (ht : ∀ v ∉ S, (U.level v).toSubgroup.map
      (G.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v))) = (U.level v).toSubgroup)
    (ha : ∃ (m : ℕ) (u w : Fin m → C_c(Ai, ℂ)),
      ∀ x, a x = ∑ s, ∫ y, u s y * w s (y⁻¹ * x) ∂U.infiniteMeasure)
    (hb : ∀ v ∉ S, ∀ z, b v z = (U.level v : Set (Gv v)).indicator (fun _ => (1 : ℂ)) z) :
    SimilitudeRefinedTensor U
      (fun v => G.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v))) a b := by
  refine similitudeRefinedTensor U _ a b
    (fun v => G.continuous_affinePointsTarget _ _) l hl ?_ ht ha hb
  intro v x
  rw [coefficientTwist_iterate, hp]
  change x ≫ 𝟙 G.X = x
  exact Category.comp_id _

end Langlands.BaseChange.Unitary
