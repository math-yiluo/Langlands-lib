import Langlands.Endoscopy.Real.ProductRealQuotient
import Langlands.Endoscopy.Real.ProductRealChamberSeed
import Langlands.Representation.RealReductive.CartanGenericCentralizer
import Langlands.Representation.RealReductive.CartanOccurrenceCoefficient
import Langlands.Representation.RealReductive.ConnectedWeylMeasures
import Langlands.Representation.RealReductive.StrongRegularityHaar
import Langlands.Representation.RealReductive.RegularCartanIncidence

/-! # Discrete occurrences from the strongly regular quotient formula -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup MeasureTheory MeasureTheory.Measure
open scoped RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {ψ : R.cartanSubgroup 𝔥 →* ℂˣ}
  {Θ : R.zeroGroup → ℂ} {c : ℂ}

local notation "H" => R.cartanSubgroup 𝔥
local notation "W" => R.cartanWeylGroup 𝔥
local notation "U" => Set.ofPred (fun t : H => R.IsRegular ((t : R.zeroGroup) : G))

/-- The strongly regular restriction of the base formula, with the scalar explicit. -/
def StrongFormula (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (ψ : H →* ℂˣ) (Θ : R.zeroGroup → ℂ)
    (c : ℂ) : Prop := ∀ t : H, R.IsStronglyRegular t → Θ t = c * weylQuotient P ψ t

include hc ht hP in
theorem continuousOn_rootQuotient (hψ : Continuous ψ) : ContinuousOn (rootQuotient P ψ) U := by
  unfold rootQuotient
  refine (Units.continuous_val.comp hψ).continuousOn.div
    (continuous_finsetProd _ fun α _ => continuous_const.sub
      (Units.continuous_val.comp (R.continuous_cartanRootCharacter 𝔥 α).inv)).continuousOn ?_
  intro t h
  refine Finset.prod_ne_zero_iff.mpr fun α hα => ?_
  rw [sub_ne_zero, Units.val_inv_eq_inv_val]
  exact fun he => cartanRootCharacter_ne_one_of_regular hc ht.1 (hP.isCartanRoot hα) t h
    (inv_eq_one.mp he.symm)

include hc ht hP in
theorem continuousOn_weylQuotient (hψ : Continuous ψ) : ContinuousOn (weylQuotient P ψ) U := by
  let _ : Finite W := R.finite_cartanWeylGroup_of_thetaStable
    (connectedRealPointsInnerType A G R hc) ht.1
  let _ : Fintype W := Fintype.ofFinite W
  unfold weylQuotient
  simp only [finsum_eq_sum_of_fintype]
  refine continuousOn_finsetSum _ fun w _ =>
    (continuousOn_rootQuotient hc ht hP hψ).comp (continuous_cartanConj w.out).continuousOn ?_
  intro t h
  let n : R.zeroGroup := w.out
  change R.IsRegular ((n : G)⁻¹ * ((t : R.zeroGroup) : G) * (n : G))
  simpa only [inv_inv] using (R.isRegular_conjugate_iff (n : G)⁻¹ ((t : R.zeroGroup) : G)).mpr h

include hc ht in
/-- Equality on strongly regular points suffices on the open regular locus. -/
theorem eqOn_regular_of_strong {f g : H → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ t : H, R.IsStronglyRegular t → f t = g t) : Set.EqOn f g U := by
  have hu : IsOpen U := R.isOpen_regularZeroGroup.preimage continuous_subtype_val
  let _ := R.isHaarMeasure_weylCartanHaar 𝔥
  refine eqOn_open_of_ae_eq (μ := R.weylCartanHaar 𝔥) ?_ hu hf hg
  apply (ae_restrict_iff' hu.measurableSet).mpr
  filter_upwards [ae_centralizer_le_cartanSubgroup hc ht.1.1 (R.weylCartanHaar 𝔥)] with t htC hr
  refine he t ⟨hr,?_⟩
  rw [← R.eq_fixedSubalgebra_of_mem_cartanSubgroup hc hr ht.1.1 t.property]
  exact htC

include hc ht hP in
theorem strongFormula_iff_expansion (hψ : Continuous ψ)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)}) :
    StrongFormula P ψ Θ c ↔ R.IsWeylAlternatingExpansion 𝔥 P Θ (R.rhoCoverCharacter 𝔥 P ψ) c := by
  rw [← quotient_iff_expansion hc ht hP ψ]
  constructor
  · intro h t hr
    exact eqOn_regular_of_strong hc ht (f := fun t => Θ t) (g := fun t => c * weylQuotient P ψ t)
      (hΘ.comp (show Continuous (fun t : H => (t : R.zeroGroup)) from continuous_subtype_val).continuousOn (fun _ h' => h'))
      (continuousOn_const.mul (continuousOn_weylQuotient hc ht hP hψ)) h hr
  · exact fun h t hr => h t hr.1

variable {μ : Measure R.zeroGroup} {χ : R.splitComponent →* ℂˣ}
  {π : HilbertRepresentation.{v,w} G} {lam : 𝔥 →ₗ[ℝ] ℂ}

include hc hP in
/-- A regular differential prevents cancellation in the Weyl fibre, so the
character in the formula occurs with a nonzero coefficient. -/
theorem StrongFormula.occurs (h : StrongFormula P ψ Θ c) (hk : R.IsCompactCartan 𝔥)
    (hψ : Continuous ψ) (hn : c ≠ 0) (hπ : R.IsDiscreteSeriesModuloSplit μ χ π)
    (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (hd : R.IsRhoCoverDifferential 𝔥 P (R.rhoCoverCharacter 𝔥 P ψ) lam)
    (hr : R.IsRegularParameter 𝔥 lam) :
    DiscreteOccurrence R 𝔥 P (R.rhoCoverCharacter 𝔥 P ψ) μ χ π := by
  have hI := connectedRealPointsInnerType A G R hc
  let _ : Finite W := R.finite_cartanWeylGroup_of_thetaStable hI hk.isThetaStableCartan
  have hη := isGenuineRhoCoverCharacter_rhoCoverCharacter P hψ
  have he := (strongFormula_iff_expansion hc hk.isEllipticCartan hP hψ hΘ.1).mp h
  obtain ⟨a,ha,ho⟩ := R.exists_rhoCoverCoefficient_of_weylAlternatingExpansion 𝔥 hI
    hk.isEllipticCartan hP hη.1 he hn (noNegative hc hk hP hd hr)
  exact ⟨hπ,hη,Θ,a,hΘ,ha,ho⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
