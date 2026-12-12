import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Shimura.PEL.HarrisFormEven
import Langlands.Shimura.Unitary.SimilitudeGramDescent
import Langlands.Global.AdelicWeilRestrictionArchimedean

/-! # Triviality of conjugate Harris similitude cocycles -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.CentralSimple.Landherr Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.AlgebraInvolution.SchemeModel
open Langlands.Shimura.FiniteUnitary Langlands.Global Langlands.CentralSimple
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "R𝔸" => (ℝ ⊗[ℚ] A)

set_option maxHeartbeats 600000 in
private theorem real_multiplier_pow_pos (m : Aˣ) (hm : harrisFieldNorm D (m : A) = 1)
    (x : R𝔸ˣ) (c : ℝˣ)
    (h : (1 : ℝ) ⊗ₜ[ℚ] (m : A) =
      (x * ((σ).baseChange ℝ).units x * scalarUnits c : R𝔸ˣ)) : 0 < (c : ℝ) ^ n := by
  let χ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let f : ℝ ⊗[ℚ] K →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℝ ℂ) χ (fun _ _ => Commute.all _ _)
  let e := harrisCenterScalarEquiv (E := E) (F := K) ℝ
  have hconj (z : ℝ ⊗[ℚ] K) :
      f (harrisRationalCenterConjugation (E := E) ℝ z) = star (f z) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, star_add, hz, hw]
    | tmul r a =>
      change (r : ℂ) * χ.toRingHom (cmConjugation E K a) =
        star ((r : ℂ) * χ.toRingHom a)
      rw [embedding_cmConjugation E K χ.toRingHom, star_mul]
      simp [mul_comm]
  let N := harrisRelativeNorm D ℝ
  let z := f (e (N (x : R𝔸)))
  have hNconj : f (e (tensorConj E K (E ⊗[ℚ] ℝ) (N (x : R𝔸)))) = star z :=
    (congrArg f (harrisCenterScalarEquiv_conj (E := E) (F := K) ℝ _)).trans (hconj _)
  have he : f (e ((1 : K) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] (c : ℝ)))) = (c : ℝ) := by
    rw [harrisCenterScalarEquiv_tmul, one_smul]
    change ((c : ℝ) : ℂ) * χ 1 = _
    rw [_root_.map_one, mul_one]
  have hN := congrArg (fun y : R𝔸 => f (e (N y))) h
  change f (e (harrisRelativeNorm D ℝ (1 ⊗ₜ[ℚ] (m : A)))) =
    f (e (harrisRelativeNorm D ℝ
      ((x : R𝔸) * (σ).baseChange ℝ x * algebraMap ℝ R𝔸 (c : ℝ)))) at hN
  simp only [harrisRelativeNorm_diagonal, hm, ← Algebra.TensorProduct.one_def,
    _root_.map_one, _root_.map_mul, harrisRelativeNorm_involution, harrisRelativeNorm_scalar,
    _root_.map_pow, he] at hN
  change (1 : ℂ) = z * f (e (tensorConj E K (E ⊗[ℚ] ℝ) (N (x : R𝔸)))) *
    ((c : ℝ) : ℂ) ^ n at hN
  rw [hNconj] at hN
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hN
  have hh : (1 : ℝ) = Complex.normSq z * (c : ℝ) ^ n := Complex.ofReal_injective hN
  have hne : z ≠ 0 := (((x.isUnit.map N.toMonoidHom).map e.toMonoidHom).map
    f.toMonoidHom).ne_zero
  exact pos_of_mul_pos_right (by rw [← hh]; exact zero_lt_one) (Complex.normSq_nonneg z)

private theorem gram_factor_of_reducedNorm_one (m : Aˣ) (hm : σ (m : A) = m)
    (hn : harrisFieldNorm D (m : A) = 1)
    (x : R𝔸ˣ) (c : ℝˣ)
    (hx : (1 : ℝ) ⊗ₜ[ℚ] (m : A) = (x * ((σ).baseChange ℝ).units x * scalarUnits c : R𝔸ˣ)) :
    ∃ (y : Aˣ) (a : ℚˣ), m = y * (σ).units y * scalarUnits a := by
  let : Module.Finite K A := D.finite
  let : Algebra.IsCentral K A := D.central
  let : IsSimpleRing A := D.simple
  let τ := harrisFixedFieldInvolution D
  let r : ℚˣ := if 0 < (c : ℝ) then 1 else -1
  let b := scalarUnits r * m
  let i := Units.map (algebraMap ℚ ℝ).toMonoidHom
  have hr : 0 < (i r * c : ℝˣ).val := by
    change 0 < ((r : ℚ) : ℝ) * (c : ℝ)
    by_cases h : 0 < (c : ℝ)
    · simp [r, h]
    · have h' : (c : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt h) c.ne_zero
      simpa [r, h] using neg_pos.mpr h'
  have hrn : (algebraMap ℚ K (r : ℚ)) ^ n = 1 := by
    by_cases h : 0 < (c : ℝ)
    · simp [r, h]
    · rcases Nat.even_or_odd n with hn' | hn'
      · simpa [r, h] using hn'.neg_one_pow (α := K)
      · exact (h (hn'.pow_pos_iff.mp (real_multiplier_pow_pos D m hn x c hx))).elim
  have hb : τ (b : A) = b := by
    change σ (algebraMap ℚ A (r : ℚ) * (m : A)) = algebraMap ℚ A (r : ℚ) * (m : A)
    rw [(σ).apply_mul, (σ).apply_algebraMap, hm, Algebra.commutes (r : ℚ) (m : A)]
  have hbN : harrisFieldNorm D (b : A) = 1 := by
    change harrisFieldNorm D (algebraMap ℚ A (r : ℚ) * (m : A)) = 1
    rw [_root_.map_mul, IsScalarTower.algebraMap_apply ℚ K, harrisFieldNorm_scalar, hrn, hn,
      mul_one]
  let t : ℝˣ := Units.mk0 (Real.sqrt (i r * c : ℝˣ).val) (Real.sqrt_pos.mpr hr).ne'
  have ht : t * t = i r * c := Units.ext (by
    change Real.sqrt _ * Real.sqrt _ = _
    rw [Real.mul_self_sqrt hr.le])
  let j := Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R𝔸).toMonoidHom
  have hj : j (scalarUnits r) = scalarUnits (i r) := by
    apply Units.ext
    change (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R𝔸) (algebraMap ℚ A (r : ℚ)) =
      algebraMap ℝ R𝔸 (algebraMap ℚ ℝ (r : ℚ))
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ]
  let σR := (σ).baseChange ℝ
  have hbR : ∃ X : R𝔸ˣ, (1 : ℝ) ⊗ₜ[ℚ] (b : A) = X * σR X := by
    refine ⟨x * scalarUnits t, ?_⟩
    have h : j m = x * σR.units x * scalarUnits c := Units.ext hx
    have h' : j b = (x * scalarUnits t) * σR.units (x * scalarUnits t) := calc
        j b = scalarUnits (i r) * (x * σR.units x * scalarUnits c) := by
          change j (scalarUnits r * m) = _
          rw [_root_.map_mul, hj, h]
        _ = x * σR.units x * scalarUnits (i r * c) := by
          rw [_root_.map_mul, ← mul_assoc, (scalarUnits_commute (i r) (x * σR.units x)).eq,
            mul_assoc]
        _ = (x * scalarUnits t) * σR.units (x * scalarUnits t) := by
          rw [units_mul, units_scalarUnits, mul_assoc x (scalarUnits t),
            ← mul_assoc (scalarUnits t) (scalarUnits t), ← _root_.map_mul, ht,
            (scalarUnits_commute (i r * c) (σR.units x)).eq, mul_assoc x]
    exact congrArg (fun u : R𝔸ˣ => (u : R𝔸)) h'
  obtain ⟨y, hy⟩ := numberFieldLandherr_of_finiteNorm E K A τ
    (harrisFixedFieldInvolution_center D) b hb (harrisInfiniteFactorOfReal D b hbR) (fun v => by
      let Kᵥ := FiniteCompletion E v
      refine ⟨1, ?_⟩
      have h : relNorm E K A Kᵥ (1 ⊗ₜ[E] (b : A)) =
          harrisFieldNorm D (b : A) ⊗ₜ[E] (1 : Kᵥ) :=
        UnitaryPoints.relativeNorm_includeRight E K A Kᵥ b
      change relNorm E K A Kᵥ (1 ⊗ₜ[E] (b : A)) = _
      rw [h, hbN, ← Algebra.TensorProduct.one_def]
      rw [_root_.map_one, mul_one])
  refine ⟨y, r⁻¹, ?_⟩
  have h : scalarUnits r * m = y * (σ).units y := Units.ext hy
  rw [← h, (scalarUnits_commute r m).eq, mul_assoc, ← _root_.map_mul, mul_inv_cancel,
    _root_.map_one, mul_one]

variable {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]

local notation "V" => (L ⊗[ℚ] A)ˣ
local notation "s" => AlgebraInvolution.baseChange (σ) L
local notation "test" => CommAlgCat.of ℚ L

/-- The algebra unit and multiplier of a finite Galois cocycle value. -/
def harrisSimilitudeCocycleValuePair (ν : Cocycle G (GaloisCocycle.cover ℚ L))
    (a : L ≃ₐ[ℚ] L) : V × Lˣ :=
  (D.rationalAffinePointsEquiv test (GaloisCocycle.value ν a)).val

local notation "valuePair" => harrisSimilitudeCocycleValuePair

set_option maxHeartbeats 1300000 in
omit [FiniteDimensional ℚ L] [IsGalois ℚ L] in
private theorem fieldNorm_eq_one_of_conjugate_primitive {ζ : Cocycle G (GaloisCocycle.cover ℚ L)}
    (q : SimilitudeGramDescent D.rationalBasis σ ζ) (w : (s).similitudes) (d : V)
    (hqp : q.primitive = d * w.val.1 * d⁻¹) (hqc : q.multiplierPrimitive = w.val.2) :
    harrisFieldNorm D (q.gram : A) = 1 := by
  let c := w.val.2
  let p := d * w.val.1 * d⁻¹
  let N := harrisRelativeNorm D L
  let Nu := Units.map N.toMonoidHom
  have hNp : Nu p = Nu w.val.1 := by simp [p, mul_assoc, Nu]
  have hNp' : N (p⁻¹ : V).val = N (w.val.1⁻¹ : V).val :=
    congrArg (fun z => z⁻¹.val) hNp
  have hI : N ((s) (p⁻¹ : V).val) = N ((s) (w.val.1⁻¹ : V).val) :=
    (harrisRelativeNorm_involution D L _).trans
      ((congrArg (tensorConj E K (E ⊗[ℚ] L)) hNp').trans
        (harrisRelativeNorm_involution D L _).symm)
  have hw : w.val.1⁻¹ * (s).units w.val.1⁻¹ * (scalarUnits c : V) = 1 := by
    have h := ((s).mem_similitudes_iff_units _).mp (w⁻¹).property
    change w.val.1⁻¹ * (s).units w.val.1⁻¹ = (scalarUnits c⁻¹ : V) at h
    rw [h, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]
  have hNprod : N ((p⁻¹ * (s).units p⁻¹ * scalarUnits c : V).val) =
      N ((w.val.1⁻¹ * (s).units w.val.1⁻¹ * scalarUnits c : V).val) := by
    change N ((p⁻¹ : V).val * (s) (p⁻¹ : V).val * algebraMap L (L ⊗[ℚ] A) (c : L)) =
      N ((w.val.1⁻¹ : V).val * (s) (w.val.1⁻¹ : V).val * algebraMap L (L ⊗[ℚ] A) (c : L))
    simp only [_root_.map_mul, hNp', hI]
  have hh : N (1 ⊗ₜ[ℚ] (q.gram : A)) =
      N ((q.primitive⁻¹ * (s).units q.primitive⁻¹ * scalarUnits q.multiplierPrimitive : V).val) :=
    congrArg N q.tensor_gram
  rw [hqp, hqc] at hh
  change N (1 ⊗ₜ[ℚ] (q.gram : A)) = N ((p⁻¹ * (s).units p⁻¹ * scalarUnits c : V).val) at hh
  rw [hNprod, hw, Units.val_one, _root_.map_one] at hh
  change harrisRelativeNorm D L (1 ⊗ₜ[ℚ] (q.gram : A)) = 1 at hh
  rw [harrisRelativeNorm_diagonal] at hh
  apply Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap E (E ⊗[ℚ] L)).injective
  simpa only [Algebra.TensorProduct.includeLeft_apply, ← Algebra.TensorProduct.one_def] using hh

/-- Conjugating the algebra-unit coordinates of a trivial similitude cocycle
by a rational algebra unit preserves triviality when the new cocycle is locally trivial
and its multiplier coordinates agree with the original ones. -/
def HarrisSimilitudeConjugateCocyclesStatement {E K A L : Type}
    [Field E] [NumberField E] [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n) : Prop :=
  ∀ (ξ ζ : Cocycle D.rationalGroupScheme (GaloisCocycle.cover ℚ L)),
    ξ.IsTrivial → ζ.LocallyTrivial → ∀ d : Aˣ,
    (∀ a : L ≃ₐ[ℚ] L, (valuePair D ζ a).1 =
      extendUnit (F := ℚ) L d * (valuePair D ξ a).1 * (extendUnit (F := ℚ) L d)⁻¹) →
    (∀ a : L ≃ₐ[ℚ] L, (valuePair D ζ a).2 = (valuePair D ξ a).2) → ζ.IsTrivial

set_option maxHeartbeats 1300000 in
theorem harrisSimilitudeCocycle_isTrivial_of_conjugate :
    HarrisSimilitudeConjugateCocyclesStatement (L := L) D := by
  intro ξ ζ hξ hζ d hu hm
  obtain ⟨f, hf⟩ := (GaloisCocycle.isTrivial_iff ξ).mp hξ
  let eL : (G).affinePoints test ≃* (s).similitudes := D.rationalAffinePointsEquiv test
  let w := eL f
  let p := (extendUnit (F := ℚ) L d) * w.val.1 * (extendUnit (F := ℚ) L d)⁻¹
  let c := w.val.2
  let j (a : L ≃ₐ[ℚ] L) := Units.map (changeCoefficients (A := A) a.toAlgHom).toMonoidHom
  have hd (a : L ≃ₐ[ℚ] L) : j a (extendUnit (F := ℚ) L d) = extendUnit (F := ℚ) L d := by
    apply Units.ext
    change changeCoefficients a.toAlgHom ((1 : L) ⊗ₜ[ℚ] (d : A)) = _
    rw [changeCoefficients_tmul, _root_.map_one]
    rfl
  have hv (a : L ≃ₐ[ℚ] L) : valuePair D ξ a =
      (w.val.1 * (j a w.val.1)⁻¹, c * (Units.map a.toMonoidHom c)⁻¹) := by
    change (eL (GaloisCocycle.value ξ a)).val = _
    have h := D.rationalAffinePointsEquiv_naturality (CommAlgCat.ofHom a.toAlgHom) f
    change eL (GaloisPoint.conjugate ℚ L G a f) = _ at h
    rw [hf, _root_.map_mul eL, _root_.map_inv eL, h]
    rfl
  have hp (a : L ≃ₐ[ℚ] L) : (valuePair D ζ a).1 = p * (j a p)⁻¹ := by
    rw [hu, hv]
    dsimp only [p, Prod.fst]
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hd]
    group
  have ha (a : L ≃ₐ[ℚ] L) :
      (valuePair D ζ a).2 = c * (Units.map a.toMonoidHom c)⁻¹ := by rw [hm, hv]
  obtain ⟨q, hqp, hqc⟩ := exists_similitudeGramDescent_of_primitives
    D.rationalBasis σ ζ p c hp ha
  have hnorm := fieldNorm_eq_one_of_conjugate_primitive D q w (extendUnit (F := ℚ) L d) hqp hqc
  let : Algebra ℚ Rat.infinitePlace.Completion :=
    InfinitePlace.Completion.instAlgebra Rat.infinitePlace ℚ
  have hloc : (ζ.baseChangePullback (Spec.algebraMap ℚ Rat.infinitePlace.Completion)).IsTrivial := by
    have h : algebraBaseMap ℚ (placeCompletion ℚ (.inl Rat.infinitePlace)) =
        Spec.algebraMap ℚ Rat.infinitePlace.Completion := by
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact Subsingleton.elim _ _
    rw [← h]
    exact hζ (.inl Rat.infinitePlace)
  let : CharZero Rat.infinitePlace.Completion :=
    charZero_of_injective_algebraMap (algebraMap ℚ Rat.infinitePlace.Completion).injective
  obtain ⟨x, a, hx⟩ := q.gramAt_of_trivialPullback D.rationalBasis σ hloc
  let π := AdelicWeilRestriction.realRatCompletion.symm.toAlgHom
  let X := Units.map (changeCoefficients (A := A) π).toMonoidHom x
  let b := Units.map π.toMonoidHom a
  have hX : (1 : ℝ) ⊗ₜ[ℚ] (q.gram : A) = (X * ((σ).baseChange ℝ).units X * scalarUnits b : R𝔸ˣ) := by
    change (1 : ℝ) ⊗ₜ[ℚ] (q.gram : A) = changeCoefficients π x.val *
      (σ).baseChange ℝ (changeCoefficients π x.val) * algebraMap ℝ R𝔸 (π a.val)
    have h := congrArg (changeCoefficients π) hx
    change changeCoefficients π ((1 : Rat.infinitePlace.Completion) ⊗ₜ[ℚ] (q.gram : A)) =
      changeCoefficients π (x.val * (σ).baseChange Rat.infinitePlace.Completion x.val *
        algebraMap Rat.infinitePlace.Completion (Rat.infinitePlace.Completion ⊗[ℚ] A) a.val) at h
    simpa only [changeCoefficients_tmul, _root_.map_one, _root_.map_mul,
      changeCoefficients_involution, changeCoefficients_scalar] using h
  obtain ⟨y, c', hy⟩ := gram_factor_of_reducedNorm_one D q.gram q.gram_symmetric hnorm X b hX
  exact q.isTrivial_of_gram_factor D.rationalBasis σ y c' hy

end Langlands.Shimura.PEL
