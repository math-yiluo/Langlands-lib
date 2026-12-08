import Langlands.Representation.Archimedean.CompactFiniteClosure
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! # Hölder pairings of matrix coefficients on compact-finite vectors -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

open FiniteVectors

section Coefficients

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (R : G →* (E →L[ℂ] E)) (N : Subgroup G) [MeasurableSpace N]
  (μ : Measure N) (p : ℝ≥0∞) (e : E)

/-- The inverse coefficient of `a`, tested against `e` and restricted to `N`. -/
def restrictedInverseCoefficient (a : E) (g : N) : ℂ := ⟪e, R g.val⁻¹ a⟫_ℂ

/-- Vectors whose inverse coefficient against `e` belongs to `L^p` on `N`. -/
def inverseCoefficientDomain : Submodule ℂ E where
  carrier := {a | MemLp (restrictedInverseCoefficient R N e a) p μ}
  zero_mem' := by
    change MemLp (restrictedInverseCoefficient R N e 0) p μ
    rw [show restrictedInverseCoefficient R N e 0 = 0 from
      funext fun _ => by simp [restrictedInverseCoefficient]]
    exact MemLp.zero
  add_mem' {a b} ha hb := by
    change MemLp (restrictedInverseCoefficient R N e (a + b)) p μ
    rw [show restrictedInverseCoefficient R N e (a + b) =
      restrictedInverseCoefficient R N e a + restrictedInverseCoefficient R N e b from
      funext fun _ => by simp [restrictedInverseCoefficient, inner_add_right, map_add]]
    exact MemLp.add ha hb
  smul_mem' c a ha := by
    change MemLp (restrictedInverseCoefficient R N e (c • a)) p μ
    rw [show restrictedInverseCoefficient R N e (c • a) =
      (fun g => c * restrictedInverseCoefficient R N e a g) from
      funext fun _ => by simp [restrictedInverseCoefficient, inner_smul_right]]
    exact MemLp.const_mul ha c

omit [MeasurableSpace N] in
theorem restrictedInverseCoefficient_translate (a : E) (h g : N) :
    restrictedInverseCoefficient R N e (R h.val a) g =
      restrictedInverseCoefficient R N e a (h⁻¹ * g) := by
  simp only [restrictedInverseCoefficient, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev,
    inv_inv, map_mul, mul_apply_eq_comp]

variable [MeasurableMul N] [μ.IsMulLeftInvariant]

theorem inverseCoefficientDomain_translate (h : N) {a : E}
    (ha : a ∈ inverseCoefficientDomain R N μ p e) :
    R h.val a ∈ inverseCoefficientDomain R N μ p e := by
  change MemLp (restrictedInverseCoefficient R N e (R h.val a)) p μ
  rw [show restrictedInverseCoefficient R N e (R h.val a) =
    (fun g => restrictedInverseCoefficient R N e a (h⁻¹ * g)) from
    funext fun g => restrictedInverseCoefficient_translate R N e a h g]
  have ha' : MemLp (restrictedInverseCoefficient R N e a) p μ := ha
  exact ha'.comp_measurePreserving (measurePreserving_mul_left μ h⁻¹)

end Coefficients

section Pairing

variable {G E F : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (R : G →* (E →L[ℂ] E)) (S : G →* (F →L[ℂ] F))
  (N : Subgroup G) [MeasurableSpace N] (μ : Measure N)
  {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q] (e : E) (f : F)

local notation "A" => inverseCoefficientDomain R N μ p e
local notation "B" => inverseCoefficientDomain S N μ q f
local notation "aC" => restrictedInverseCoefficient R N e
local notation "bC" => restrictedInverseCoefficient S N f

include hpq in
theorem integrable_holderCoefficientProduct {a : E} {b : F}
    (ha : a ∈ A) (hb : b ∈ B) :
    Integrable (fun g => bC b g * conj (aC a g)) μ := by
  let _ : ENNReal.HolderConjugate q p := hpq.symm
  exact (show MemLp (bC b) q μ from hb).integrable_mul
    (show MemLp (aC a) p μ from ha).star

include hpq in
/-- The pairing with a fixed coefficient of `R` is linear in the second vector. -/
def holderCoefficientPairing (a : A) : B →ₗ[ℂ] ℂ where
  toFun b := ∫ g, bC b g * conj (aC a g) ∂μ
  map_add' x y := by
    change (∫ g, bC (x.val + y.val) g * conj (aC a g) ∂μ) = _
    simp only [restrictedInverseCoefficient, map_add, inner_add_right, add_mul]
    exact integral_add
      (integrable_holderCoefficientProduct R S N μ e f a.prop x.prop)
      (integrable_holderCoefficientProduct R S N μ e f a.prop y.prop)
  map_smul' c x := by
    change (∫ g, bC (c • x.val) g * conj (aC a g) ∂μ) = _
    simp only [restrictedInverseCoefficient, map_smul, inner_smul_right, smul_eq_mul,
      mul_assoc, integral_const_mul, RingHom.id_apply]

include hpq in
theorem holderCoefficientPairing_apply (a : A) (b : B) :
    holderCoefficientPairing R S N μ e f a b = ∫ g, bC b g * conj (aC a g) ∂μ := rfl

include hpq in
theorem holderCoefficientPairing_swap (a : A) (b : B) :
    letI : ENNReal.HolderConjugate q p := hpq.symm
    holderCoefficientPairing R S N μ e f a b =
      conj (holderCoefficientPairing S R N μ f e b a) := by
  simp only [holderCoefficientPairing_apply, ← integral_conj]
  apply integral_congr_ae (Eventually.of_forall fun g => ?_)
  rw [map_mul, Complex.conj_conj, mul_comm]

variable [MeasurableMul N] [μ.IsMulLeftInvariant]

include hpq in
theorem holderCoefficientPairing_translate (a : A) (b : B) (h : N) :
    holderCoefficientPairing R S N μ e f
      ⟨R h.val a, inverseCoefficientDomain_translate R N μ p e h a.prop⟩
      ⟨S h.val b, inverseCoefficientDomain_translate S N μ q f h b.prop⟩ =
    holderCoefficientPairing R S N μ e f a b := by
  simp only [holderCoefficientPairing_apply, restrictedInverseCoefficient_translate]
  exact integral_mul_left_eq_self (fun g => bC b g * conj (aC a g)) h⁻¹

end Pairing

section Averaging

variable {X J : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X]
  (ν : Measure X) [IsFiniteMeasure ν]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
  (μ : Measure J) [μ.IsMulLeftInvariant] [SFinite μ]
  {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q]

omit [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [BorelSpace J]
  [SecondCountableTopology J] [μ.IsMulLeftInvariant] [SFinite μ] in
include hpq in
private theorem integral_norm_mul_le_eLpNorm {f g : J → ℂ} (hf : MemLp f p μ)
    (hg : MemLp g q μ) :
    ∫ j, ‖f j * g j‖ ∂μ ≤ (eLpNorm f p μ * eLpNorm g q μ).toReal := by
  have hle : eLpNorm (f * g) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
    change eLpNorm (fun j => f j * g j) 1 μ ≤ _
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := 1)
      (fun a b : ℂ => a * b) 1 continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp)
  have hfin : eLpNorm f p μ * eLpNorm g q μ ≠ ∞ := ENNReal.mul_ne_top hf.ne hg.ne
  have hmeas : AEStronglyMeasurable (f * g) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  change ∫ j, ‖(f * g) j‖ ∂μ ≤ _
  rw [integral_norm_eq_lintegral_enorm hmeas, ← eLpNorm_one_eq_lintegral_enorm hmeas]
  exact ENNReal.toReal_mono hfin hle

omit [SecondCountableTopology X] in
include hpq in
/-- A compactly weighted family of left translates in `L^p` can be paired under the product
integral with a fixed function in `L^q`. -/
private theorem integrable_weighted_translate_product {f g : J → ℂ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) (hfc : Continuous f) (j : C(X, J)) (w : C(X, ℂ)) :
    Integrable (fun z : X × J => w z.1 * (f ((j z.1)⁻¹ * z.2) * g z.2)) (ν.prod μ) := by
  let k : X × J → ℂ := fun z => f ((j z.1)⁻¹ * z.2) * g z.2
  have hc : Continuous fun z : X × J => f ((j z.1)⁻¹ * z.2) :=
    hfc.comp (((j.continuous.comp continuous_fst).inv).mul continuous_snd)
  have hmeas : AEStronglyMeasurable k (ν.prod μ) :=
    hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
  have hint : Integrable k (ν.prod μ) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact (hf.comp_measurePreserving (measurePreserving_mul_left μ (j x)⁻¹)).integrable_mul hg
    · refine Integrable.of_bound hmeas.norm.integral_prod_right'
        ((eLpNorm f p μ * eLpNorm g q μ).toReal) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h := integral_norm_mul_le_eLpNorm μ
        (hf.comp_measurePreserving (measurePreserving_mul_left μ (j x)⁻¹)) hg
      rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_mul_left μ _)]
        at h
      exact h
  exact hint.bdd_mul (w.continuous.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => w.norm_coe_le_norm z.1)

end Averaging

section CompactPairing

variable {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (R : G →* (E →L[ℂ] E)) (S : G →* (F →L[ℂ] F))
  (N : Subgroup G) [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  (μ : Measure N) [μ.IsMulLeftInvariant] [SFinite μ]
  {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q] (e : E) (f : F)
  (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsFiniteMeasure ν]
  (hKN : K ≤ N) (hS : IsContinuousRepresentation S)

local notation "A" => inverseCoefficientDomain R N μ p e
local notation "B" => inverseCoefficientDomain S N μ q f
local notation "β" => holderCoefficientPairing R S N μ e f
local notation "aC" => restrictedInverseCoefficient R N e
local notation "bC" => restrictedInverseCoefficient S N f
local notation "jG" => (ContinuousMap.mk Subtype.val continuous_subtype_val : C(K, G))
local notation "T" => compactWeightedOrbit ν S hS jG

include hpq in
private theorem holderCoefficientPairing_average (a : A) (b : B) (w : C(K, ℂ))
    (hb : T w b ∈ B) :
    β a ⟨T w b, hb⟩ =
      ∫ k, w k * β a ⟨S k.val b,
        inverseCoefficientDomain_translate S N μ q f ⟨k.val, hKN k.prop⟩ b.prop⟩ ∂ν := by
  let j : C(K, N) := ⟨fun k => ⟨k.val, hKN k.prop⟩, continuous_subtype_val.subtype_mk _⟩
  let _ : ENNReal.HolderConjugate q p := hpq.symm
  have hbc : Continuous (bC b) :=
    continuous_const.inner (hS.comp ((continuous_subtype_val.inv).prodMk continuous_const))
  let H : K × N → ℂ := fun z => w z.1 * (bC b ((j z.1)⁻¹ * z.2) * conj (aC a z.2))
  have hint : Integrable H (ν.prod μ) :=
    integrable_weighted_translate_product ν μ (show MemLp (bC b) q μ from b.prop)
      (show MemLp (aC a) p μ from a.prop).star hbc j w
  have htrans (k : K) (g : N) : bC (S k.val b) g = bC b ((j k)⁻¹ * g) :=
    restrictedInverseCoefficient_translate S N f b (j k) g
  simp only [holderCoefficientPairing_apply, htrans]
  change (∫ g, bC (T w b) g * conj (aC a g) ∂μ) =
    ∫ k, w k * (∫ g, bC b ((j k)⁻¹ * g) * conj (aC a g) ∂μ) ∂ν
  calc
    _ = ∫ g, ∫ k, H (k, g) ∂ν ∂μ := by
      apply integral_congr_ae (Eventually.of_forall fun g => ?_)
      let L : F →L[ℂ] ℂ := (innerSL ℂ f).comp (S g.val⁻¹)
      have hav := integrable_compactWeightedOrbit ν S hS jG w (b : F)
      change L (T w b) * conj (aC a g) = _
      rw [compactWeightedOrbit_apply, ← L.integral_comp_comm hav, ← integral_mul_const]
      apply integral_congr_ae (Eventually.of_forall fun k => ?_)
      change L (w k • S k.val b) * conj (aC a g) = H (k, g)
      rw [map_smul, smul_eq_mul, mul_assoc]
      congr 2
      exact restrictedInverseCoefficient_translate S N f b (j k) g
    _ = ∫ z, H z ∂(ν.prod μ) := (integral_prod_symm H hint).symm
    _ = _ := by
      rw [integral_prod H hint]
      simp only [H, integral_const_mul]

variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include hpq ν hKN hS in
/-- With a compact-finite first vector, the Hölder pairing extends to a continuous
functional of the second vector. Compact averaging reduces each summand to a
functional on a finite-dimensional range. -/
theorem exists_continuous_holderCoefficientPairing
    (hR : IsContinuousRepresentation R)
    (hu : ∀ (k : K) x y, ⟪R k.val x, R k.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hadm : IsAdmissible S K)
    (hA : ∀ a, IsFiniteVector (normCompactRepresentation K R) a → a ∈ A)
    (hB : ∀ b, IsFiniteVector (normCompactRepresentation K S) b → b ∈ B)
    (a : E) (ha : IsFiniteVector (normCompactRepresentation K R) a) :
    ∃ L : F →L[ℂ] ℂ, ∀ b : B, β ⟨a, hA a ha⟩ b = L b := by
  let ρ := normCompactRepresentation K R
  let V := orbitSubrepresentation ρ a
  let : FiniteDimensional ℂ V.toSubmodule := ha
  let d := Module.finrank ℂ V.toSubmodule
  let c := Module.finBasis ℂ V.toSubmodule
  let basis := stdOrthonormalBasis ℂ V.toSubmodule
  let u : V.toSubmodule := ⟨a, self_mem_orbitSpan ρ a⟩
  let τ := KFiniteDual.subMatrix V
  have hτ : Continuous τ := continuous_normCompact_subMatrix K R hR V
  let W : (Fin d → ℂ) →ₗ[ℂ] C(K, ℂ) :=
    { toFun v := ⟨fun k => ⟪u, V.toRepresentation k⁻¹ (c.equivFun.symm v)⟫_ℂ,
        continuous_const.inner
          ((hR.comp ((continuous_subtype_val.inv).prodMk continuous_const)).subtype_mk _)⟩
      map_add' v z := by
        ext k
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add, inner_add_right]
      map_smul' t v := by
        ext k
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply,
          map_smul, inner_smul_right, smul_eq_mul] }
  have hW (k x : K) (v : Fin d → ℂ) : W (τ k *ᵥ v) x = W v (k⁻¹ * x) := by
    change ⟪u, V.toRepresentation x⁻¹ (c.equivFun.symm (τ k *ᵥ v))⟫_ℂ =
      ⟪u, V.toRepresentation (k⁻¹ * x)⁻¹ (c.equivFun.symm v)⟫_ℂ
    rw [← KFiniteDual.coordRep_apply, KFiniteDual.equivFun_symm_coordRep, mul_inv_rev, inv_inv,
      map_mul, Module.End.mul_apply]
  let w (i : Fin d) := W (c.equivFun (basis i))
  let bi (i : Fin d) : A := ⟨basis i, hA (basis i)
    (isFiniteVector_of_mem ρ V (basis i).prop)⟩
  let Ti (i : Fin d) := T (w i)
  have hTi (i : Fin d) : (Ti i).toLinearMap.range ≤ B := by
    rintro _ ⟨v, rfl⟩
    exact hB _ (isFiniteVector_compactWeightedOrbit K ν S hS τ W hW
      (c.equivFun (basis i)) v)
  let Li (i : Fin d) : F →L[ℂ] ℂ :=
    letI : FiniteDimensional ℂ (Ti i).toLinearMap.range :=
      finiteDimensional_range_compactWeightedOrbit K ν S hS τ W hW hadm hτ
        (c.equivFun (basis i))
    ((β (bi i)).comp (Submodule.inclusion (hTi i))).toContinuousLinearMap.comp
      (Ti i).rangeRestrict
  refine ⟨∑ i, Li i, fun b => ?_⟩
  let a₀ : A := ⟨a, hA a ha⟩
  let j (k : K) : N := ⟨k.val, hKN k.prop⟩
  let bj (k : K) : B := ⟨S k.val b, inverseCoefficientDomain_translate S N μ q f (j k) b.prop⟩
  let rk (k : K) (i : Fin d) : A :=
    ⟨R k.val⁻¹ (bi i), inverseCoefficientDomain_translate R N μ p e (j k)⁻¹ (bi i).prop⟩
  have hsum (k : K) : (∑ i, conj (w i k) • rk k i) = a₀ := by
    have hw (i : Fin d) : conj (w i k) = ⟪basis i, V.toRepresentation k u⟫_ℂ := by
      change conj ⟪u, V.toRepresentation k⁻¹ (c.equivFun.symm (c.equivFun (basis i)))⟫_ℂ = _
      rw [LinearEquiv.symm_apply_apply, inner_conj_symm]
      change ⟪R k.val⁻¹ (basis i : E), a⟫_ℂ = ⟪(basis i : E), R k.val a⟫_ℂ
      rw [← hu k, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, hw]
    change (∑ i, ⟪basis i, V.toRepresentation k u⟫_ℂ • R k.val⁻¹ (basis i : E)) = a
    simp_rw [← map_smul]
    rw [← _root_.map_sum]
    have h := congrArg V.toSubmodule.subtype (basis.sum_repr' (V.toRepresentation k u))
    simp only [_root_.map_sum, map_smul] at h
    change (∑ i, ⟪basis i, V.toRepresentation k u⟫_ℂ • (basis i : E)) = R k.val a at h
    rw [h]
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hpoint (k : K) : β a₀ b = ∑ i, w i k * β (bi i) (bj k) := by
    let _ : ENNReal.HolderConjugate q p := hpq.symm
    rw [← hsum k, holderCoefficientPairing_swap R S N μ e f, _root_.map_sum, _root_.map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, map_mul, Complex.conj_conj,
      ← holderCoefficientPairing_swap R S N μ e f]
    congr 1
    have h := holderCoefficientPairing_translate R S N μ e f (rk k i) b (j k)
    have he : (⟨R (j k).val (rk k i), inverseCoefficientDomain_translate R N μ p e
        (j k) (rk k i).prop⟩ : A) = bi i := by
      apply Subtype.ext
      change R k.val (R k.val⁻¹ (bi i : E)) = bi i
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [he] at h
    exact h.symm
  have hint (i : Fin d) : Integrable (fun k => w i k * β (bi i) (bj k)) ν := by
    let jN : C(K, N) := ⟨j, continuous_subtype_val.subtype_mk _⟩
    let _ : ENNReal.HolderConjugate q p := hpq.symm
    have hc : Continuous (bC b) :=
      continuous_const.inner (hS.comp ((continuous_subtype_val.inv).prodMk continuous_const))
    have h := integrable_weighted_translate_product ν μ (show MemLp (bC b) q μ from b.prop)
      (show MemLp (aC (bi i)) p μ from (bi i).prop).star hc jN (w i)
    have hs := h.integral_prod_left
    change Integrable (fun k => ∫ g, w i k * (bC b ((jN k)⁻¹ * g) * conj (aC (bi i) g)) ∂μ)
      ν at hs
    have htrans (k : K) (g : N) : bC (bj k) g = bC b ((jN k)⁻¹ * g) :=
      restrictedInverseCoefficient_translate S N f b (jN k) g
    simpa only [holderCoefficientPairing_apply, htrans, integral_const_mul]
      using hs
  calc
    β a₀ b = ∫ _ : K, β a₀ b ∂ν := by simp
    _ = ∫ k, ∑ i, w i k * β (bi i) (bj k) ∂ν :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∑ i, ∫ k, w i k * β (bi i) (bj k) ∂ν :=
      integral_finsetSum _ (fun i _ => hint i)
    _ = (∑ i, Li i) b := by
      rw [_root_.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact (holderCoefficientPairing_average R S N μ e f K ν hKN hS (bi i) b (w i)
        (hTi i ⟨b, rfl⟩)).symm

end CompactPairing

end Langlands.Archimedean
