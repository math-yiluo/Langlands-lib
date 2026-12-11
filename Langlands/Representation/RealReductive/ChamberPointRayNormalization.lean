import Langlands.Representation.RealReductive.ChamberPointStandardFace
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.ZeroLeviRho
import Mathlib.Algebra.DirectSum.LinearMap

/-! # Normalization of an affine ray through a standard face -/

set_option autoImplicit false

noncomputable section

open Filter Module
open scoped BigOperators

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

private def splitCommutator (X : 𝔸) : Module.End ℝ 𝔸 :=
  LinearMap.mulLeft ℝ X - LinearMap.mulRight ℝ X

private theorem splitCommutator_mapsTo_rootSpace (H : P₀.splitPart)
    (α : Module.Dual ℝ P₀.splitPart) :
    Set.MapsTo (splitCommutator (H : 𝔸)) (P₀.rootSpace α) (P₀.rootSpace α) := by
  intro X hX
  change (H : 𝔸) * X - X * H ∈ P₀.rootSpace α
  rw [(P₀.mem_rootSpace.mp hX).2 H]
  exact Submodule.smul_mem _ _ hX

private theorem trace_splitCommutator (H : P₀.splitPart)
    (s : Finset (Module.Dual ℝ P₀.splitPart)) (V : Submodule ℝ 𝔸)
    (hV : V = ⨆ α ∈ s, P₀.rootSpace α)
    (h : Set.MapsTo (splitCommutator (H : 𝔸)) V V) :
    LinearMap.trace ℝ V ((splitCommutator (H : 𝔸)).restrict h) =
      ∑ α ∈ s, (finrank ℝ (P₀.rootSpace α) : ℝ) * α H := by
  rw [LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup s
    (P₀.iSupIndep_rootSpace.comp Subtype.val_injective) (P₀.splitCommutator_mapsTo_rootSpace H)
    V hV h]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hscalar : (splitCommutator (H : 𝔸)).restrict (P₀.splitCommutator_mapsTo_rootSpace H α) =
      α H • LinearMap.id := by
    ext X
    exact (P₀.mem_rootSpace.mp X.property).2 H
  rw [hscalar, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

/-- The minimal half-sum restricts to the half-sum for the chamber-point parabolic. -/
def ChamberPointRhoStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) (H₀ : P₀.splitPart) (hH₀ : H₀ ∈ P₀.closedPositiveChamber)
    (H : (P₀.chamberPointParabolic hmin H₀).splitPart),
      P₀.rho ((P₀.chamberPointStandardFace hmin hH₀).inclusion H) =
        (P₀.chamberPointParabolic hmin H₀).rho H

theorem chamberPointRho : P₀.ChamberPointRhoStatement := by
  classical
  intro hmin H₀ hH₀ H
  let P := P₀.chamberPointParabolic hmin H₀
  let ι := (P₀.chamberPointStandardFace hmin hH₀).inclusion
  let s := P₀.positiveRoots_finite.toFinset.filter fun α => 0 < α H₀
  have hP : P.nilradical = ⨆ β ∈ P.positiveRoots_finite.toFinset, P.rootSpace β := by
    simp only [Set.Finite.mem_toFinset, nilradical]
  have hP₀ : P.nilradical = ⨆ α ∈ s, P₀.rootSpace α := by
    change (P₀.chamberPointParabolic hmin H₀).nilradical = _
    rw [P₀.chamberPointParabolic_nilradical_eq hmin hH₀]
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hmaps : Set.MapsTo (splitCommutator (H : 𝔸)) P.nilradical P.nilradical := by
    rw [hP]
    exact LinearMap.mapsTo_biSup_of_mapsTo _ (P.splitCommutator_mapsTo_rootSpace H)
  have htrace := (P₀.trace_splitCommutator (ι H) s P.nilradical hP₀ hmaps).symm.trans
    (P.trace_splitCommutator H _ P.nilradical hP hmaps)
  have hzero : ∑ α ∈ P₀.positiveRoots_finite.toFinset with ¬0 < α H₀,
      (finrank ℝ (P₀.rootSpace α) : ℝ) * α (ι H) = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hα
    rcases P₀.restrict_positiveRoot_chamberPoint hmin hH₀
      (P₀.positiveRoots_finite.mem_toFinset.mp ha) with ⟨_, hz⟩ | ⟨hp, _⟩
    · have hαH : α (ι H) = 0 := LinearMap.congr_fun hz H
      rw [hαH, mul_zero]
    · exact (hn hp).elim
  change P₀.rho (ι H) = P.rho H
  rw [P₀.rho_apply, P.rho_apply, ← Finset.sum_filter_add_sum_filter_not _ (fun α => 0 < α H₀),
    hzero, add_zero, htrace]

/-- An affine ray in an open face direction eventually enters the open minimal chamber
if its base point is strictly positive on the roots that vanish on the face. -/
theorem eventually_chamberPoint_affineRay (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart}
    (hH₀ : H₀ ∈ P₀.closedPositiveChamber) {H : (P₀.chamberPointParabolic hmin H₀).splitPart}
    (hH : H ∈ (P₀.chamberPointParabolic hmin H₀).openPositiveChamber) {T : P₀.splitPart}
    (hT : ∀ α ∈ P₀.positiveRoots, α H₀ = 0 → 0 < α T) :
    ∀ᶠ t : ℝ in atTop,
      (P₀.chamberPointStandardFace hmin hH₀).inclusion (t • H) + T ∈ P₀.openPositiveChamber := by
  let ι := (P₀.chamberPointStandardFace hmin hH₀).inclusion
  change ∀ᶠ t : ℝ in atTop, ∀ α ∈ P₀.positiveRoots, 0 < α (ι (t • H) + T)
  refine (eventually_all_finite P₀.positiveRoots_finite).2 fun α hα => ?_
  rcases P₀.restrict_positiveRoot_chamberPoint hmin hH₀ hα with ⟨hz, he⟩ | ⟨_, hp⟩
  · refine Eventually.of_forall fun t => ?_
    have ht : α (ι (t • H)) = 0 := LinearMap.congr_fun he (t • H)
    rw [map_add, ht, zero_add]
    exact hT α hα hz
  · have hdir : 0 < α (ι H) := hH _ hp
    filter_upwards [eventually_gt_atTop (-α T / α (ι H))] with t ht
    have ht' := (div_lt_iff₀ hdir).mp ht
    rw [map_add, map_smul ι, map_smul α, smul_eq_mul]
    linarith

end Langlands.RealReductive.ParabolicPair
