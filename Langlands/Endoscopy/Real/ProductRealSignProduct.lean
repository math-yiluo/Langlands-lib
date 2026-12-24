import Langlands.Endoscopy.Real.ProductRealSignedSeries
import Langlands.Endoscopy.Real.ProductRealReflect
import Langlands.Endoscopy.Real.ProductRealSpectrum

/-! # The chamber correction as a product over coroots -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM
open scoped RealReductive

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "hell" => IsCompactCartan.isEllipticCartan R ht
local notation "hI" => connectedRealPointsInnerType A G R hc

/-- A negative evaluation contributes one sign change. -/
def chamberFactor (x : ℝ) : ℂ := if x < 0 then -1 else 1

include ht hP in
theorem mem_parameterChamber_iff (lam α : 𝔥 →ₗ[ℝ] ℂ) :
    α ∈ parameterChamber hc P lam ↔ R.IsCartanRoot 𝔥 α ∧ 0 < R.rootPairing 𝔥 lam α := by
  rw [mem_parameterChamber hc hP]
  refine and_congr_right fun hα => ?_
  unfold zeroCartanIdentityComponentRestriction
  rw [(R.zeroReductive hI).rootPairing_identityComponentCartanFormEquiv _
    (R.isCartanSubalgebra_zeroCartanSubalgebra hI ht.1),
    R.rootPairing_zeroCartanRootRestriction hI ht.1 lam hα]

include ht hP in
theorem chamberDiff (lam : 𝔥 →ₗ[ℝ] ℂ) :
    parameterChamber hc P lam \ P =
      (P.filter fun α => R.compactCartanCorootEvaluation α lam < 0).image Neg.neg := by
  ext α
  rw [Finset.mem_sdiff, mem_parameterChamber_iff hc ht hP, hP.1 α, Finset.mem_image]
  constructor
  · rintro ⟨⟨ha,hpos⟩,hn⟩
    have hm := ha.resolve_left hn
    have hr := (hP.1 (-α)).mpr (Or.inl hm)
    have hp := R.rootPairing_self_pos_of_isEllipticCartan hI hell hr
    refine ⟨-α, Finset.mem_filter.mpr ⟨hm,?_⟩, neg_neg _⟩
    rw [compactCartanCorootEvaluation_apply, R.rootPairing_neg ht.2 lam]
    exact mul_neg_of_pos_of_neg (div_pos (by norm_num) hp) (neg_neg_of_pos hpos)
  · rintro ⟨β,hb,rfl⟩
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hb
    have hr := (hP.1 β).mpr (Or.inl hm)
    have hp := R.rootPairing_self_pos_of_isEllipticCartan hI hell hr
    rw [compactCartanCorootEvaluation_apply] at hn
    rw [neg_neg, R.rootPairing_neg ht.2, neg_pos]
    exact ⟨⟨Or.inr hm, neg_of_mul_neg_right hn (div_pos (by norm_num) hp).le⟩,hP.2.1 β hm⟩

include ht hP in
theorem parameterSign_product (lam : 𝔥 →ₗ[ℝ] ℂ) :
    parameterSign hc P lam = identityComponentCartanNumeratorSign P P hc *
      ∏ α ∈ P, chamberFactor (R.compactCartanCorootEvaluation α lam) := by
  unfold parameterSign identityComponentCartanNumeratorSign chamberFactor
  rw [chamberDiff hc ht hP, Finset.card_image_of_injective _ neg_injective,
    Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one,
    ← Finset.prod_filter, Finset.prod_const]

namespace Frame
variable {s : Shape} (F : Frame R 𝔥 P s)

theorem weightForm_coroot (hF : F.StandardCoroots) (e : Index s → ℤ)
    (j : Index s) (r : RootAt j) :
    R.compactCartanCorootEvaluation (F.index ⟨j,r⟩).val (F.weightForm e) =
      corootValue (fun i => (e i : ℝ)) j r := by
  rw [weightForm, map_sum]
  simp only [map_smul, hF j r, smul_eq_mul]
  rcases r with _ | ⟨i,_|_⟩ <;>
    simp [corootValue, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

include ht hP in
theorem weightForm_sign_product (hind : LinearIndependent ℝ F.form) (e : Index s → ℤ) :
    parameterSign hc P (F.weightForm e) = identityComponentCartanNumeratorSign P P hc *
      ∏ j : Index s, ∏ r : RootAt j, chamberFactor (corootValue (fun i => (e i : ℝ)) j r) := by
  rw [parameterSign_product hc ht hP, ← Finset.prod_coe_sort, ← Fintype.prod_sigma']
  congr 1
  symm
  apply Fintype.prod_equiv F.index
  rintro ⟨j,r⟩
  rw [F.weightForm_coroot (F.standardCoroots hI ht hP hind)]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
