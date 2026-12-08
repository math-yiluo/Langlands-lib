import Langlands.Covering.KazhdanPatterson.KPSectionAverageBasics
import Mathlib.Topology.Homeomorph.Quotient

/-! # Weyl transport of the Eisenstein section average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global NumberField
open _root_.MeasureTheory
open scoped NNReal

universe u v

section Quotients

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (H S : Subgroup E) (x : E)

local notation "H'" => H.map ((MulAut.conj x : E ≃* E) : E →* E)
local notation "e" => (MulEquiv.subgroupMap (MulAut.conj x) H : H ≃* H')
local notation "Q" => H ⧸ S.subgroupOf H
local notation "Q'" => H' ⧸ S.subgroupOf H'

variable (hx : ∀ a : E, MulAut.conj x a ∈ S ↔ a ∈ S)

/-- Conjugation by an element normalizing `S` transports the quotient of `H` by its
intersection with `S` to the corresponding quotient of the conjugate of `H`. -/
def kpSectionConjugateQuotient : Q ≃ₜ Q' :=
  Homeomorph.Quotient.congr
    { toEquiv := MulEquiv.toEquiv e
      continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _ }
    (fun a b => by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change (a⁻¹ * b : H).val ∈ S ↔ ((e a)⁻¹ * (e b) : H').val ∈ S
      rw [← map_inv e, ← map_mul e]
      exact (hx ((a⁻¹ * b : H) : E)).symm)

@[simp]
theorem kpSectionConjugateQuotient_mk (h : H) :
    kpSectionConjugateQuotient H S x hx (h : Q) =
      QuotientGroup.mk (s := S.subgroupOf H') (e h) := rfl

private theorem kpSectionConjugateQuotient_symm_smul (h : H) (q : Q') :
    (kpSectionConjugateQuotient H S x hx).symm (e h • q) =
      h • (kpSectionConjugateQuotient H S x hx).symm q := by
  obtain ⟨q, rfl⟩ := (kpSectionConjugateQuotient H S x hx).surjective q
  apply (kpSectionConjugateQuotient H S x hx).injective
  simp only [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  induction q using Quotient.inductionOn' with
  | _ k =>
    change QuotientGroup.mk (s := S.subgroupOf H') (e h * e k) =
      kpSectionConjugateQuotient H S x hx (↑(h * k) : Q)
    rw [kpSectionConjugateQuotient_mk, map_mul]

local instance weylConjugationQuotientMeasurableSpace : MeasurableSpace Q := borel Q
local instance weylConjugationQuotientBorelSpace : BorelSpace Q := ⟨rfl⟩
local instance weylConjugationTargetMeasurableSpace : MeasurableSpace Q' := borel Q'
local instance weylConjugationTargetBorelSpace : BorelSpace Q' := ⟨rfl⟩

/-- An invariant measure on the conjugate quotient pulls back to an invariant measure
on the original quotient. -/
theorem smulInvariantMeasure_map_kpSectionConjugateQuotient_symm
    (μ' : Measure Q') [SMulInvariantMeasure H' Q' μ'] :
    SMulInvariantMeasure H Q (μ'.map (kpSectionConjugateQuotient H S x hx).symm) := by
  let d := kpSectionConjugateQuotient H S x hx
  constructor
  intro h A hA
  have hpre : d.symm ⁻¹' ((h • ·) ⁻¹' A) = (e h • ·) ⁻¹' (d.symm ⁻¹' A) := by
    ext q
    simp only [Set.mem_preimage, d, kpSectionConjugateQuotient_symm_smul]
  rw [Measure.map_apply d.symm.measurable (hA.preimage (measurable_const_smul h)),
    Measure.map_apply d.symm.measurable hA, hpre, measure_preimage_smul]

end Quotients

section Intertwining

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

local instance weylConjugationAdeleMeasurableSpace : MeasurableSpace (Adeles K) := borel _

private theorem borelIntertwiningIntegral_comp_mul_left_weyl (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (L : upperUnipotent r (Adeles K) →* E) (hL : IsCompatibleBorelLift U L)
    (ν : Measure (Adeles K)) [SigmaFinite ν] [ν.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) (m m' : E)
    (hm : m ∈ borelPreimage p) (hm' : m' ∈ borelPreimage p)
    (hT' : m' ∈ borelTorusPreimage p)
    (hc : (s (GroupScheme.GeneralLinear.permGL K w))⁻¹ * m' *
      s (GroupScheme.GeneralLinear.permGL K w) = m) (g : E) :
    (borelHalfModulus p ⟨m, hm⟩ : ℂ) * borelIntertwiningIntegral U ν w f (m' * g) =
      (borelHalfModulus p ⟨m', hm'⟩ : ℂ) *
        borelIntertwiningIntegral U ν w (fun z => f (m * z)) g := by
  obtain ⟨t, ht⟩ := mem_borelTorusPreimage_iff.mp hT'
  let P := weylMinusPattern w⁻¹
  let hP := weylMinusTransitive w⁻¹
  let eP := unitriangularPatternEquiv (R := Adeles K) P hP
  let a := s (GroupScheme.GeneralLinear.permGL K w)
  let c (ij : UnitriangularPatternEntry P) := (t ij.val.val.1)⁻¹ * t ij.val.val.2
  let F (X : UnitriangularPatternEntry P → Adeles K) := f (m * (a⁻¹ * L (eP.symm X).val * g))
  let b (i : Fin r) : ℝ := ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ)
  have hchange : borelIntertwiningIntegral U ν w f (m' * g) =
      ((∏ ij : UnitriangularPatternEntry P, b ij.val.val.1 / b ij.val.val.2 : ℝ) : ℂ) *
        borelIntertwiningIntegral U ν w (fun z => f (m * z)) g := by
    rw [borelIntertwiningIntegral_eq_pattern U L hL ν, borelIntertwiningIntegral_eq_pattern U L hL ν]
    change ∫ X, f (a⁻¹ * L (eP.symm X).val * (m' * g)) ∂(Measure.pi fun _ => ν) =
      _ * ∫ X, F X ∂(Measure.pi fun _ => ν)
    calc ∫ X, f (a⁻¹ * L (eP.symm X).val * (m' * g)) ∂(Measure.pi fun _ => ν)
        = ∫ X, F (fun ij => (c ij : Adeles K) * X ij) ∂(Measure.pi fun _ => ν) := by
          congr 1
          funext X
          have hconj := lift_patternDiagonalConj hn hcent hpow L (hL.proj_apply U) P hP t m' ht
            (eP.symm X)
          have hX : patternDiagonalConj P hP t (eP.symm X) =
              eP.symm (fun ij => (c ij : Adeles K) * X ij) := by
            apply eP.injective
            rw [eP.apply_symm_apply]
            exact unitriangularPatternEquiv_patternDiagonalConj P hP t X
          unfold F
          rw [← hX, ← hconj, ← hc]
          congr 1
          dsimp only [a]
          group
      _ = _ := by
        rw [integral_pi_idele_mul ν c F]
        congr 2
        apply Finset.prod_congr rfl
        intro ij _
        simp only [c, b, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
          NNReal.coe_mul, NNReal.coe_inv, mul_inv, inv_inv, div_eq_mul_inv]
  have hpa : p a = GroupScheme.GeneralLinear.permGL (Adeles K) w := by
    rw [show p a = _ from U.map_rational _, permGL_eq_permutation,
      CuspidalPairEisenstein.rational_permutation, permGL_eq_permutation]
  have hpm : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (t ∘ w) := by
    rw [← hc, map_mul, map_mul, map_inv, hpa, ht, permGL_inv_mul_diagonalMatrixUnits_mul]
  have hb (i : Fin r) : 0 < b i := NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full K (t i)).ne_zero)
  rw [hchange, ← mul_assoc, borelHalfModulus_of_map_eq_diagonal hm hpm,
    borelHalfModulus_of_map_eq_diagonal hm' ht, ← Complex.ofReal_mul]
  congr 2
  exact prod_rpow_borelRho_comp_perm_mul w b hb

/-- After Weyl conjugation, the Jacobian of the unipotent change of variables is absorbed
by the half modulus in the section-average factors. -/
theorem borelIntertwiningIntegral_comp_mul_left_sectionFactor_inv (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (L : upperUnipotent r (Adeles K) →* E) (hL : IsCompatibleBorelLift U L)
    (ν : Measure (Adeles K)) [SigmaFinite ν] [ν.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) {H H' : Subgroup E}
    {hB : H ≤ borelPreimage p} {hB' : H' ≤ borelPreimage p} (hT' : H' ≤ borelTorusPreimage p)
    {χ : H →* ℂˣ} {χ' : H' →* ℂˣ} (h : H) (h' : H')
    (hc : (s (GroupScheme.GeneralLinear.permGL K w))⁻¹ * (h' : E) *
      s (GroupScheme.GeneralLinear.permGL K w) = h) (hχ : χ' h' = χ h) (g : E) :
    borelIntertwiningIntegral U ν w (fun z => (kpSectionFactor p H hB χ h)⁻¹ * f (h * z)) g =
      (kpSectionFactor p H' hB' χ' h')⁻¹ * borelIntertwiningIntegral U ν w f (h' * g) := by
  have hconst : borelIntertwiningIntegral U ν w
      (fun z => (kpSectionFactor p H hB χ h)⁻¹ * f (h * z)) g =
      (kpSectionFactor p H hB χ h)⁻¹ * borelIntertwiningIntegral U ν w (fun z => f (h * z)) g := by
    exact integral_const_mul _ _
  have hδ := borelIntertwiningIntegral_comp_mul_left_weyl U hn hcent hpow L hL ν w f h h'
    (hB h.2) (hB' h'.2) (hT' h'.2) hc g
  rw [hconst, kpSectionFactor_apply, kpSectionFactor_apply, hχ]
  field_simp [Units.ne_zero]
  linear_combination -hδ

end Intertwining

end Langlands.KazhdanPatterson
