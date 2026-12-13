import Langlands.Global.AdelicRestrictedProductTest
import Langlands.GroupScheme.AffinePointTotallyDisconnected
import Langlands.Topology.LocallyProfiniteProof
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.TraceFormula.GlobalizationFiniteTest

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

section Product

variable {I : Type} [Fintype I] {G : Type} [Group G] [TopologicalSpace G]
  {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  (e : G ≃ₜ* ∀ i, H i) (f : ∀ i, H i → ℂ)

/-- A product of compactly supported tests in independent coordinates has compact support. -/
theorem hasCompactSupport_chartProduct [∀ i, T2Space (H i)]
    (hc : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport fun g => ∏ i, f i (e g i) := by
  have h : HasCompactSupport fun x : ∀ i, H i => ∏ i, f i (x i) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i => (hc i).isCompact)
    intro x hx
    exact Set.mem_univ_pi.mpr fun i => subset_tsupport _
      (fun hi => hx (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  exact h.comp_homeomorph e.toHomeomorph

theorem isLocallyConstant_chartProduct (hl : ∀ i, IsLocallyConstant (f i)) :
    IsLocallyConstant fun g => ∏ i, f i (e g i) :=
  GlobalizationTensor.isLocallyConstant_finsetProd Finset.univ (fun i g => f i (e g i))
    fun i _ => (hl i).comp_continuous ((continuous_apply i).comp e.continuous)

end Product

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Regularity of an infinite factor, testing smoothness after projection from
the full archimedean point group. -/
def IsArchimedeanTestAt (w : NumberField.InfinitePlace F)
    (φ : PlaceGroupPoints F G (.inl w) → ℂ) : Prop :=
  Continuous φ ∧ HasCompactSupport φ ∧
    (fun x => φ (InfiniteAdelicGroupPoints.atPlace F G w x)) ∈ InfinitePlotSmoothFunctions F G

private theorem exists_local_compactOpen (p : FinitePlace F) :
    ∃ V : OpenSubgroup (PlaceGroupPoints F G (.inr p)), IsCompact (V : Set (PlaceGroupPoints F G (.inr p))) := by
  let := placeGroupPoints_totallyDisconnectedSpace F G p
  obtain ⟨V, hV, -⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (PlaceGroupPoints F G (.inr p))).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2
      Set.univ Filter.univ_mem
  exact ⟨V, hV⟩

variable (S : Finset (FinitePlace F)) (K : ∀ i, Subgroup (PlaceGroupPoints F G i))

/-- Only the subgroups off the selected set occur in the restricted product. -/
private theorem exists_auxiliary_levels (hint : IsUniformlyIntegral F G K)
    (hae : ∀ x : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
      atPlace F G (.inr p) x ∈ K (.inr p))
    (hoff : ∀ p ∉ S, IsOpen (K (.inr p) : Set (PlaceGroupPoints F G (.inr p))) ∧
      IsCompact (K (.inr p) : Set (PlaceGroupPoints F G (.inr p)))) :
    ∃ L : ∀ i, Subgroup (PlaceGroupPoints F G i), IsUniformlyIntegral F G L ∧
      (∀ x : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
        atPlace F G (.inr p) x ∈ L (.inr p)) ∧
      (∀ p, IsOpen (L (.inr p) : Set (PlaceGroupPoints F G (.inr p))) ∧
      IsCompact (L (.inr p) : Set (PlaceGroupPoints F G (.inr p)))) ∧
      ∀ p ∉ S, L (.inr p) = K (.inr p) := by
  choose V hV using exists_local_compactOpen F G
  let L : ∀ i, Subgroup (PlaceGroupPoints F G i) := fun i => match i with
    | .inl w => K (.inl w)
    | .inr p => if p ∈ S then (V p).toSubgroup else K (.inr p)
  have he (p) (hp : p ∉ S) : L (.inr p) = K (.inr p) := by simp [L, hp]
  refine ⟨L, hint.of_eventuallyEq ?_, ?_, ?_, he⟩
  · filter_upwards [(Finset.univ.disjSum S).eventually_cofinite_notMem] with i hi
    cases i with
    | inl w => rfl
    | inr p => exact he p fun h => hi (Finset.inr_mem_disjSum.mpr h)
  · intro x
    filter_upwards [hae x, S.eventually_cofinite_notMem] with p hp hpS
    rwa [he p hpS]
  · intro p
    by_cases hp : p ∈ S
    · rw [show L (.inr p) = (V p).toSubgroup by simp [L, hp]]
      exact ⟨(V p).isOpen, hV p⟩
    · rw [he p hp]
      exact hoff p hp

/-- A factorization with regular local tests gives an adelic test. Openness
and compactness of the level subgroups are required only away from `S`. -/
theorem isAdelicTestFunction_of_factorization (hint : IsUniformlyIntegral F G K)
    (hae : ∀ x : AdelicGroupPoints F G, ∀ᶠ p : FinitePlace F in cofinite,
      atPlace F G (.inr p) x ∈ K (.inr p))
    (hoff : ∀ p ∉ S, IsOpen (K (.inr p) : Set (PlaceGroupPoints F G (.inr p))) ∧
      IsCompact (K (.inr p) : Set (PlaceGroupPoints F G (.inr p))))
    (φ : ∀ i, PlaceGroupPoints F G i → ℂ)
    (hinfty : ∀ w, IsArchimedeanTestAt F G w (φ (.inl w)))
    (hfin : ∀ p ∈ S, IsLocallyConstant (φ (.inr p)) ∧ HasCompactSupport (φ (.inr p)))
    (f : AdelicGroupPoints F G → ℂ)
    (hfac : IsAdelicFactorization F (Finset.univ.disjSum S) φ K f) :
    IsAdelicTestFunction F G f := by
  obtain ⟨L, hL, hLae, hLoc, he⟩ := exists_auxiliary_levels F G S K hint hae hoff
  let ψ := fun x : InfiniteAdelicGroupPoints F G =>
    ∏ w, φ (.inl w) (InfiniteAdelicGroupPoints.atPlace F G w x)
  have hc : Continuous ψ := continuous_finsetProd _ fun w _ =>
    (hinfty w).1.comp (InfiniteAdelicGroupPoints.atPlace F G w).continuous_toFun
  let : ∀ w, T2Space (InfinitePlaceGroupPoints F G w) :=
    fun w => PlaceGroupPoints.t2Space F G (.inl w)
  have hk : HasCompactSupport ψ := hasCompactSupport_chartProduct
    (InfiniteAdelicGroupPoints.completions F G) (fun w => φ (.inl w)) (fun w => (hinfty w).2.1)
  have hs : ψ ∈ InfinitePlotSmoothFunctions F G := by
    intro V _ _ M _ _ p hp
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
      constructor
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff
    exact contMDiff_finsetProd fun w _ => (hinfty w).2.2 V M p hp
  have h := isAdelicTestFunction_restrictedProduct F G L hL hLae
    (fun p => (hLoc p).1) (fun p => (hLoc p).2) S ψ hc hk hs (fun p => φ (.inr p)) hfin
  convert h using 1
  funext x
  have hmem : (∀ i ∉ Finset.univ.disjSum S, atPlace F G i x ∈ K i) ↔
      ∀ p ∉ S, atPlace F G (.inr p) x ∈ L (.inr p) := by
    constructor
    · intro hx p hp
      rw [he p hp]
      exact hx _ fun h => hp (Finset.inr_mem_disjSum.mp h)
    · rintro hx (w | p) hi
      · exact (hi (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))).elim
      · have hp : p ∉ S := fun h => hi (Finset.inr_mem_disjSum.mpr h)
        rw [← he p hp]
        exact hx p hp
  rw [hfac x]
  simp only [Set.indicator, Set.mem_ofPred_eq, hmem, Finset.prod_disjSum, ψ]
  have hinf (w : NumberField.InfinitePlace F) : atPlace F G (.inl w) x =
      InfiniteAdelicGroupPoints.atPlace F G w (infinite F G x) :=
    atInfinitePlace_eq_atPlace_infinite F G w x
  simp only [hinf]

end Langlands.Shimura.HarrisClozel
