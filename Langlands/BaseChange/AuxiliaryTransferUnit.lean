import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.AuxiliaryWeylIntegral
import Langlands.BaseChange.AuxiliaryRestrictionIntegral
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The transfer factor at integral elements with a regular residue

Let `E/F` be a cyclic extension of nonarchimedean local fields with an integral basis `b`,
and `u ∈ GL_m(O_E)` such that the residue of its restriction `ι(u) ∈ GL_{md}(O_F)` has a
separable characteristic polynomial. Then the resultant product `Δ̃(u)` of Henniart–Herb
§3.2 (printed p. 139) is a unit, the residue of `u` has a separable characteristic polynomial,
and the first transfer factor `Δ^{H,1}(u)` is `1`.
-/

noncomputable section

open _root_.Polynomial ValuativeRel

namespace Langlands.BaseChange.AuxiliaryTransfer

open Langlands.JacquetLanglands Langlands.BaseChange.ResidueRigidity

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] {d : ℕ} {b : Module.Basis (Fin d) F E}

/-- The ring homomorphism `O_F → O_E`. -/
def _root_.Langlands.BaseChange.ResidueRigidity.IsIntegralBasis.integerMap (hb : IsIntegralBasis b) : 𝒪[F] →+* 𝒪[E] :=
  (algebraMap F E).restrict 𝒪[F] 𝒪[E] (fun x hx => (hb.algebraMap_mem_iff x).2 hx)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem _root_.Langlands.BaseChange.ResidueRigidity.IsIntegralBasis.integerMap_coe (hb : IsIntegralBasis b) (x : 𝒪[F]) :
    (hb.integerMap x : E) = algebraMap F E x :=
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem _root_.Langlands.BaseChange.ResidueRigidity.IsIntegralBasis.isLocalHom_integerMap (hb : IsIntegralBasis b) :
    IsLocalHom hb.integerMap := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have hmul : algebraMap F E x.val * y.val = 1 := congrArg Subtype.val hy
  have hx0 : x.val ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hmul
    exact zero_ne_one hmul
  have hinv : algebraMap F E x.val⁻¹ = y.val := by
    rw [map_inv₀]
    exact inv_eq_of_mul_eq_one_right hmul
  have hm : x.val⁻¹ ∈ 𝒪[F] := (hb.algebraMap_mem_iff _).1 (by rw [hinv]; exact y.property)
  refine isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹, hm⟩, Subtype.ext ?_⟩
  exact mul_inv_cancel₀ hx0

theorem valuation_eq_one_of_isUnit {K : Type*} [Field K] [ValuativeRel K] {x : 𝒪[K]}
    (hx : IsUnit x) : valuation K (x : K) = 1 :=
  (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.1 hx

theorem isUnit_of_residue_ne_zero {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x : 𝒪[K]} (hx : IsLocalRing.residue 𝒪[K] x ≠ 0) :
    IsUnit x := by
  by_contra h
  exact hx ((IsLocalRing.residue_eq_zero_iff x).2 h)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
/-- The norm of an integral unit of `E` has valuation one. -/
theorem valuation_norm_eq_one (hb : IsIntegralBasis b) {x : E} (hx0 : x ≠ 0) (hx : x ∈ 𝒪[E])
    (hxi : x⁻¹ ∈ 𝒪[E]) : valuation F (Algebra.norm F x) = 1 := by
  classical
  have hint : ∀ y ∈ 𝒪[E], Algebra.norm F y ∈ 𝒪[F] := by
    intro y hy
    rw [Algebra.norm_eq_matrix_det b]
    have hM := (hb.leftMulMatrix_mem_iff y).2 hy
    have hEq : Algebra.leftMulMatrix b y =
        (Matrix.of fun k l => (⟨Algebra.leftMulMatrix b y k l, hM k l⟩ : 𝒪[F])).map
          𝒪[F].subtype := by
      ext k l
      rfl
    rw [hEq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact SetLike.coe_mem _
  have h1 := hint x hx
  have h2 := hint x⁻¹ hxi
  have hprod : Algebra.norm F x * Algebra.norm F x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  rw [Valuation.mem_integer_iff] at h1 h2
  have h3 := congrArg (valuation F) hprod
  rw [map_mul, map_one] at h3
  apply le_antisymm h1
  by_contra hlt
  push Not at hlt
  have : valuation F (Algebra.norm F x) * valuation F (Algebra.norm F x⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

theorem residueNormalizedAbsoluteValue_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : K} (hx : valuation K x = 1) :
    LocalField.residueNormalizedAbsoluteValue K x = 1 := by
  rw [Langlands.Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq (y := 1)
    (by rw [hx, map_one]), map_one]

variable (hb : IsIntegralBasis b) {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d) {m : ℕ}
  (w : Matrix.GeneralLinearGroup (Fin m) 𝒪[E])
  (hsep : ((hb.restrictionIntegral m (w : Matrix (Fin m) (Fin m) 𝒪[E])).map
    (IsLocalRing.residue 𝒪[F])).charpoly.Separable)
include hb hσ hsep

/-- **Unit resultants.** -/
theorem valuation_cyclicResultantProduct_eq_one_and_separable :
    valuation E (cyclicResultantProduct σ d (integralMap w)) = 1 ∧
      ((w : Matrix (Fin m) (Fin m) 𝒪[E]).map (IsLocalRing.residue 𝒪[E])).charpoly.Separable := by
  classical
  have := hb.isLocalHom_integerMap
  set A := (w : Matrix (Fin m) (Fin m) 𝒪[E])
  set ZG := hb.restrictionIntegral m A
  set Q : Fin d → E[X] := fun i => ((A.map 𝒪[E].subtype).map
    ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E → E)).charpoly
  have hprodE : (ZG.charpoly.map hb.integerMap).map 𝒪[E].subtype = ∏ i, Q i := by
    have h1 := charpoly_restrictionMatrixAlgHom hσ b (A.map 𝒪[E].subtype)
    rw [← hb.restrictionIntegral_map, Matrix.charpoly_map, Polynomial.map_map] at h1
    rw [Polynomial.map_map]
    exact h1
  have hmonE : (ZG.charpoly.map hb.integerMap).Monic := (Matrix.charpoly_monic ZG).map _
  have hQ : ∀ i, ∃ Q' : 𝒪[E][X], Q'.Monic ∧ Q'.map 𝒪[E].subtype = Q i := by
    intro i
    have hdvd : Q i ∣ (ZG.charpoly.map hb.integerMap).map (algebraMap 𝒪[E] E) := by
      change Q i ∣ (ZG.charpoly.map hb.integerMap).map 𝒪[E].subtype
      rw [hprodE]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨Q', hQ'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd E hmonE hdvd
    have hmon : (Q i).Monic := Matrix.charpoly_monic _
    rw [hmon.leadingCoeff, C_1, mul_one] at hQ'
    refine ⟨Q', monic_of_injective (f := algebraMap 𝒪[E] E) Subtype.val_injective
      (by rw [hQ']; exact hmon), hQ'⟩
  choose Q' hQ'mon hQ'map using hQ
  have hprodO : ZG.charpoly.map hb.integerMap = ∏ i, Q' i := by
    apply map_injective 𝒪[E].subtype Subtype.val_injective
    rw [hprodE, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => (hQ'map i).symm
  set rE := IsLocalRing.residue 𝒪[E]
  set ρ := IsLocalRing.ResidueField.map hb.integerMap
  have hsepE : (∏ i, (Q' i).map rE).Separable := by
    rw [← Polynomial.map_prod, ← hprodO, Polynomial.map_map]
    have h2 : rE.comp hb.integerMap = ρ.comp (IsLocalRing.residue 𝒪[F]) :=
      (IsLocalRing.ResidueField.map_comp_residue hb.integerMap).symm
    rw [h2, ← Polynomial.map_map, ← Matrix.charpoly_map]
    exact hsep.map
  have hcop : ∀ i j, i ≠ j → IsCoprime ((Q' i).map rE) ((Q' j).map rE) := by
    intro i j hij
    apply Polynomial.Separable.isCoprime
    apply hsepE.of_dvd
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    exact dvd_mul_right _ _
  have hres : ∀ i j : Fin d, i ≠ j →
      valuation E (charpolyResultant (entrywiseAut (σ ^ (i : ℕ)) m (integralMap w))
        (entrywiseAut (σ ^ (j : ℕ)) m (integralMap w))) = 1 := by
    intro i j hij
    have e1 : charpolyResultant (entrywiseAut (σ ^ (i : ℕ)) m (integralMap w))
        (entrywiseAut (σ ^ (j : ℕ)) m (integralMap w)) =
        (((Q' i).resultant (Q' j) : 𝒪[E]) : E) := by
      unfold charpolyResultant
      change (Q i).resultant (Q j) = _
      rw [← hQ'map i, ← hQ'map j, (hQ'mon i).natDegree_map, (hQ'mon j).natDegree_map]
      exact Polynomial.resultant_map_map _ _ _ _ _
    rw [e1]
    apply valuation_eq_one_of_isUnit
    apply isUnit_of_residue_ne_zero
    rw [← Polynomial.resultant_map_map, ← (hQ'mon i).natDegree_map rE,
      ← (hQ'mon j).natDegree_map rE]
    exact Polynomial.resultant_ne_zero _ _ (hcop i j hij)
  refine ⟨?_, ?_⟩
  · rw [cyclicResultantProduct_eq, orderedPairProduct, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_prod]
    exact Finset.prod_eq_one fun j hj => hres i j (ne_of_lt (Finset.mem_Ioi.1 hj))
  · have h0 : Q' ⟨0, hσ.pos⟩ = A.charpoly := by
      apply map_injective 𝒪[E].subtype Subtype.val_injective
      rw [hQ'map, ← Matrix.charpoly_map]
      change ((A.map 𝒪[E].subtype).map ((σ ^ 0 : E ≃ₐ[F] E) : E → E)).charpoly = _
      congr 1
    have := hsepE.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨0, hσ.pos⟩))
    rw [h0, ← Matrix.charpoly_map] at this
    exact this

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] hσ hsep in
/-- The restriction of `integralMap w` is the image of the integral restriction of `w`. -/
theorem restrictionEmbedding_integralMap :
    restrictionEmbedding b m (integralMap w) =
      integralMap (Units.map (hb.restrictionIntegral m).toMonoidHom w) := by
  apply Units.ext
  rw [restrictionEmbedding_val, integralMap_val, integralMap_val]
  exact (hb.restrictionIntegral_map _).symm

/-- **The first transfer factor is `1`.** -/
theorem inductionTransferFactorOne_eq_one :
    inductionTransferFactorOne b (integralMap w) = 1 := by
  obtain ⟨-, hsepH⟩ := valuation_cyclicResultantProduct_eq_one_and_separable hb hσ w hsep
  unfold inductionTransferFactorOne
  have hG : valuation F (weylDiscriminant (restrictionEmbedding b m (integralMap w))) = 1 := by
    rw [restrictionEmbedding_integralMap hb w]
    exact valuation_weylDiscriminant_eq_one _ hsep
  have hHv : valuation E (weylDiscriminant (integralMap w)) = 1 :=
    valuation_weylDiscriminant_eq_one _ hsepH
  have hHmem : weylDiscriminant (integralMap w) ∈ 𝒪[E] := by
    rw [Valuation.mem_integer_iff, hHv]
  have hHinv : (weylDiscriminant (integralMap w))⁻¹ ∈ 𝒪[E] := by
    rw [Valuation.mem_integer_iff, map_inv₀, hHv, inv_one]
  have hH0 : weylDiscriminant (integralMap w) ≠ 0 := by
    intro h
    rw [h, map_zero] at hHv
    exact zero_ne_one hHv
  rw [residueNormalizedAbsoluteValue_eq_one hG,
    residueNormalizedAbsoluteValue_eq_one (valuation_norm_eq_one hb hH0 hHmem hHinv),
    Real.sqrt_one, div_one]

/-- **The transfer factor at a regular integral element** is `κ(a)` for the element
`a ∈ Fˣ` with image `e₀ Δ̃`. -/
theorem exists_inductionTransferFactor_eq (κ : Fˣ →* Circle) {e₀ : E} (he₀ : e₀ ≠ 0)
    (he : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) :
    ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d (integralMap w) ∧
      inductionTransferFactor b κ σ e₀ (integralMap w) = ((κ a : Circle) : ℂ) := by
  obtain ⟨hv, -⟩ := valuation_cyclicResultantProduct_eq_one_and_separable hb hσ w hsep
  have hz : cyclicResultantProduct σ d (integralMap w) ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_mul_cyclicResultantProduct hσ _ hz he₀ he
  refine ⟨a, ha, ?_⟩
  unfold inductionTransferFactor
  rw [inductionTransferFactorOne_eq_one hb hσ w hsep,
    inductionTransferFactorTwo_eq_of_algebraMap κ e₀ ha, Complex.ofReal_one, one_mul]

end Langlands.BaseChange.AuxiliaryTransfer

namespace Langlands.BaseChange.AuxiliaryTransfer

open Langlands.JacquetLanglands Langlands.BaseChange.ResidueRigidity

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] {d : ℕ} {b : Module.Basis (Fin d) F E}

/-- **Constancy.** The transfer factor takes the same value at all integral elements whose
restrictions have separable residual characteristic polynomials, if `κ` is trivial on the
units of `F`. -/
theorem inductionTransferFactor_eq_of_separable (hb : IsIntegralBasis b) {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) {m : ℕ} (w w' : Matrix.GeneralLinearGroup (Fin m) 𝒪[E])
    (hsep : ((hb.restrictionIntegral m (w : Matrix (Fin m) (Fin m) 𝒪[E])).map
      (IsLocalRing.residue 𝒪[F])).charpoly.Separable)
    (hsep' : ((hb.restrictionIntegral m (w' : Matrix (Fin m) (Fin m) 𝒪[E])).map
      (IsLocalRing.residue 𝒪[F])).charpoly.Separable)
    (κ : Fˣ →* Circle) (hκ : ∀ v : Fˣ, valuation F (v : F) = 1 → κ v = 1) {e₀ : E}
    (he₀ : e₀ ≠ 0) (he : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) :
    inductionTransferFactor b κ σ e₀ (integralMap w) =
      inductionTransferFactor b κ σ e₀ (integralMap w') := by
  obtain ⟨a, ha, hΔ⟩ := exists_inductionTransferFactor_eq hb hσ w hsep κ he₀ he
  obtain ⟨a', ha', hΔ'⟩ := exists_inductionTransferFactor_eq hb hσ w' hsep' κ he₀ he
  rw [hΔ, hΔ']
  obtain ⟨hv, -⟩ := valuation_cyclicResultantProduct_eq_one_and_separable hb hσ w hsep
  obtain ⟨hv', -⟩ := valuation_cyclicResultantProduct_eq_one_and_separable hb hσ w' hsep'
  have hratio : valuation E (algebraMap F E ((a / a' : Fˣ) : F)) = 1 := by
    rw [Units.val_div_eq_div_val, map_div₀, ha, ha', map_div₀, map_mul, map_mul, hv, hv',
      mul_one]
    exact div_self (by rwa [Ne, Valuation.zero_iff])
  have hmem : ((a / a' : Fˣ) : F) ∈ 𝒪[F] := by
    rw [← hb.algebraMap_mem_iff, Valuation.mem_integer_iff, hratio]
  have hmem' : ((a / a' : Fˣ) : F)⁻¹ ∈ 𝒪[F] := by
    rw [← hb.algebraMap_mem_iff, Valuation.mem_integer_iff, map_inv₀, map_inv₀, hratio, inv_one]
  have hval : valuation F ((a / a' : Fˣ) : F) = 1 := by
    have hu : IsUnit (⟨_, hmem⟩ : 𝒪[F]) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hmem'⟩, Subtype.ext
        (mul_inv_cancel₀ (Units.ne_zero (a / a')))⟩
    exact valuation_eq_one_of_isUnit hu
  have hk := hκ _ hval
  rw [_root_.map_div, div_eq_one] at hk
  rw [hk]

end Langlands.BaseChange.AuxiliaryTransfer
