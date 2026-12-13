import Langlands.BaseChange.Unitary.SimilitudeTwistedGramLocalization

/-! # Realization of twisted Gram coordinates -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Algebra (tensorNormUnits)
open Langlands.TraceFormula
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

section Abstract

variable {B C D : Type} [CommGroup B] [CommGroup C] [CommGroup D]
  {j : C →* D} {s : B →* B} {t : D →* D} {q : B →* D} {l : ℕ}
  {x₀ : B} {d₀ : D}

private theorem orbit_shift (x : B) :
    cyclicOrbitProduct s l (s x) * x = cyclicOrbitProduct s l x * s^[l] x := by
  induction l with
  | zero => simp [cyclicOrbitProduct]
  | succ m ih =>
    simp only [cyclicOrbitProduct, Finset.prod_range_succ] at ih ⊢
    rw [mul_right_comm _ _ x, ih, Function.iterate_succ_apply]

private theorem realize_parameter (hs : ∀ w, s^[l] w = w) (hj : ∀ a, t (j a) = j a)
    (hst : ∀ w, q (s w) = t (q w)) (h₀ : q x₀ = d₀ / t d₀) (a : C) (d : D)
    (hd : ∃ w, q w = d / (d₀ * j a)) :
    ∃ x : B, cyclicOrbitProduct s l x = cyclicOrbitProduct s l x₀ ∧
      q x = d / t d ∧ IsCyclicResolutionCoordinate j s q x₀ d₀ x d a := by
  obtain ⟨w, hw⟩ := hd
  let x := x₀ / (s w / w)
  have he : cyclicOrbitProduct s l (s w) = cyclicOrbitProduct s l w := by
    have H := orbit_shift (s := s) (l := l) w
    rw [hs, mul_left_inj] at H
    exact H
  refine ⟨x, ?_, ?_, w, ?_, ?_⟩
  · dsimp [x]
    rw [cyclicOrbitProduct_div, cyclicOrbitProduct_div, he, div_self', div_one]
  · dsimp [x]
    rw [map_div, map_div, hst, h₀, hw, map_div, map_mul, hj]
    rw [div_div_div_comm (t d), mul_div_mul_right_eq_div, div_div_eq_mul_div,
      div_mul_div_cancel, div_self', one_div, inv_div]
  · dsimp [x]
    rw [div_div_cancel_left, inv_div]
  · rw [hw]
    rw [div_mul_eq_mul_div, mul_div_mul_right_eq_div]

end Abstract

variable {k K P B R L : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [Field L] [Algebra k L]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  {e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g} {σ : L ≃ₐ[k] L} {l : ℕ}
local notation "F" => L ⊗[k] R
local notation "τ" => coefficientConjugate k L R σ
local notation "ι" => cyclicInclusion k L R
local notation "Tw" => coefficientUnits (B := B) τ
local notation "emb" => gramCentralizerMap (K := K) (R := F) e
local notation "fixEmb" => gramFixedUnits (K := K) (R := F) e
local notation "invAlg" => s.baseChange (F)

omit [Algebra k P] [IsScalarTower k K P] in
theorem ambientMap_iterate (h : IsCyclicAlgebra σ l) (x : Ambient k K P (F)) :
    (ambientMap τ)^[l] x = x := by
  have he (m : ℕ) : (ambientMap τ)^[m] x =
      ambientMap (coefficientConjugate k L R (σ ^ m)) x := by
    induction m with
    | zero =>
      rw [pow_zero, coefficientConjugate_one]
      apply Prod.ext
      · apply Units.ext
        change x.1.val = centralizerMap K P (AlgHom.id k (F)) x.1.val
        rw [centralizerMap_id]
        rfl
      · rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', coefficientConjugate_mul, ambientMap_comp_apply]
  rw [he, h.pow_eq_one, ← pow_zero σ, ← he]
  rfl

variable [FiniteDimensional K P]

omit [Algebra k P] [IsScalarTower k K P] in
private theorem resolution_of_mk_eq {u v : (FixedAlgebra k K R)ˣ}
    (he : (QuotientGroup.mk u : NormQuotient k K P R) = QuotientGroup.mk v) :
    ∃ w, resolution k K P R w = u / v := by
  rw [QuotientGroup.eq_iff_div_mem] at he
  exact he

set_option maxHeartbeats 600000 in
theorem GramReference.norm_components (r : GramReference (R := R) (K := K) e σ l) :
    similitudeOrderedNorm Tw l (emb r.unit.1) = extendUnit (F) (s.underlyingUnit g) ∧
    similitudeOrderedNorm (Units.map (τ).toMonoidHom) l r.unit.2 =
      (invAlg).multiplier (s.diagonalPoints (F) g) := by
  obtain ⟨x, hx, hr⟩ := r.norm_eq
  have hg := hx.map ι
  unfold IsAmbientCyclicNorm at hr
  rw [← similitudeOrderedNorm_commutative] at hr
  let T : Ambient k K P (F) →* Ambient k K P (F) := ambientMap τ
  let f : Ambient k K P (F) →* ((F) ⊗[k] B)ˣ := (emb).comp (MonoidHom.fst _ _)
  let u : Ambient k K P (F) →* (F)ˣ := MonoidHom.snd _ _
  constructor
  · exact (similitudeOrderedNorm_map f (T := T) (S := Tw)
      (fun p => gramCentralizerMap_naturality e τ p.1) l r.unit).symm.trans
        ((congrArg f hr).trans hg.1)
  · exact (similitudeOrderedNorm_map u (T := T) (S := Units.map (τ).toMonoidHom)
      (fun _ => rfl) l r.unit).symm.trans ((congrArg u hr).trans hg.2)

variable [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]
  (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
  (h : IsCyclicAlgebra σ l)

include hn h in
set_option maxHeartbeats 900000 in
theorem GramReference.exists_point (r : GramReference (R := R) (K := K) e σ l)
    (W : ((F) ⊗[k] B)ˣ) (hw : (invAlg).leftGram W = fixEmb r.parameter) :
    ∃ (y : (invAlg).similitudes) (w : TwistedGramWitness (R := R) (K := K) e σ l y),
      w.ambient = r.unit ∧ w.parameter = r.parameter ∧ w.conjugator = W := by
  let u := W⁻¹ * (emb r.unit.1 * Tw W)
  have hu : W * u = emb r.unit.1 * Tw W := mul_inv_cancel_left _ _
  have hσ : (invAlg).leftGram (Tw W) = fixEmb (fixedUnitMap K τ r.parameter) := by
    rw [← coefficientUnits_leftGram, hw]
    exact gramFixedUnits_naturality e τ _
  have hN (p : (CentralizerAlgebra k K P (F))ˣ) :
      (invAlg).leftGram (emb p) = fixEmb (tensorNormUnits K P (FixedAlgebra k K (F)) p) := by
    have H := gramCentralizerUnits_gram e hn p
    rw [gramCentralizerUnits_val] at H
    exact H
  have hy := (twisted_gram_scalar_iff (E := emb) (I := fixEmb)
    (j := scalarUnits (k := k) (K := K) (R := F)) (N := tensorNormUnits K P (FixedAlgebra k K (F)))
    (c := r.unit.2) (gramFixedUnits_injective (K := K) (R := F) e)
    (gramFixedUnits_scalar (K := K) (R := F) e) hN (gramCentralizerMap_commute (K := K) (R := F) e)
    hw hσ hu).mpr r.resolution_eq
  let y : (invAlg).similitudes := ⟨(u, r.unit.2), ((invAlg).mem_similitudes_iff_units _).mpr hy⟩
  obtain ⟨h₁, h₂⟩ := r.norm_components
  have H := similitudeOrderedNorm_intertwine (T := Tw) (x := emb r.unit.1) l hu
  rw [coefficientUnits_iterate h, h₁] at H
  exact ⟨y, ⟨W, H, h₂, r.unit.1, hu, r.parameter, hw⟩, rfl, rfl, rfl⟩

omit [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P] in
include h in
set_option maxHeartbeats 700000 in
theorem GramReference.change (r : GramReference (R := R) (K := K) e σ l)
    (hd : ResolutionDescent k K P L R σ l) (a : (FixedAlgebra k K R)ˣ)
    (d : (FixedAlgebra k K (F))ˣ)
    (he : (QuotientGroup.mk d : NormQuotient k K P (F)) =
      QuotientGroup.mk (r.parameter * fixedUnitMap K ι a)) :
    ∃ r' : GramReference (R := R) (K := K) e σ l, r'.parameter = d ∧
      IsCyclicResolutionCoordinate (fixedUnitMap K ι) (ambientMap τ) (resolution k K P (F))
        r.unit r.parameter r'.unit r'.parameter a := by
  obtain ⟨x, hx, hr⟩ := r.norm_eq
  have hex := realize_parameter (B := Ambient k K P (F))
    (C := (FixedAlgebra k K R)ˣ) (D := (FixedAlgebra k K (F))ˣ)
    (j := fixedUnitMap K ι) (t := fixedUnitMap K τ) (q := resolution k K P (F))
    (s := ambientMap (K := K) (P := P) τ) (l := l) (x₀ := r.unit)
    (ambientMap_iterate (R := R) (K := K) (P := P) h) hd.2.fixed (resolution_map (K := K) (P := P) τ) r.resolution_eq a d
      (resolution_of_mk_eq (K := K) (P := P) (R := F) he)
  exact hex.elim fun b hb => ⟨⟨b, d, ⟨x, hx, Eq.trans hb.1 hr⟩, hb.2.1⟩, rfl, hb.2.2⟩

include hn h in
set_option maxHeartbeats 700000 in
theorem GramReference.realize (r : GramReference (R := R) (K := K) e σ l)
    (hd : ResolutionDescent k K P L R σ l) (a : (FixedAlgebra k K R)ˣ)
    (d : (FixedAlgebra k K (F))ˣ) (W : ((F) ⊗[k] B)ˣ) (hw : (invAlg).leftGram W = fixEmb d)
    (he : (QuotientGroup.mk d : NormQuotient k K P (F)) =
      QuotientGroup.mk (r.parameter * fixedUnitMap K ι a)) :
    ∃ y, IsTwistedGramCoordinate r y (QuotientGroup.mk a) := by
  obtain ⟨r', hd', hc⟩ := GramReference.change h r hd a d he
  have hw' : (invAlg).leftGram W = fixEmb r'.parameter := hw.trans (congrArg (fixEmb) hd'.symm)
  obtain ⟨y, w, h₁, h₂, -⟩ := GramReference.exists_point (R := R) (e := e) hn h r' W hw'
  refine ⟨y, w, a, ?_, rfl⟩
  rw [h₁, h₂]
  exact hc

local notation "act" => (show (invAlg).similitudes →* (invAlg).similitudes from s.pointsMap τ)

omit [FiniteDimensional K P] [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P] in
private theorem orderedNorm_eq_of_conjugator_eq {y z : (invAlg).similitudes}
    (w : TwistedGramWitness (R := R) (K := K) e σ l y)
    (v : TwistedGramWitness (R := R) (K := K) e σ l z) (he : v.conjugator = w.conjugator) :
    similitudeOrderedNorm act l y = similitudeOrderedNorm act l z := by
  apply Subtype.ext
  apply Prod.ext
  · change (invAlg).underlyingUnit _ = (invAlg).underlyingUnit _
    rw [similitudeOrderedNorm_map (invAlg).underlyingUnit (T := act) (S := Tw) (fun _ => rfl),
      similitudeOrderedNorm_map (invAlg).underlyingUnit (T := act) (S := Tw) (fun _ => rfl)]
    have hv := v.norm_eq
    rw [he] at hv
    exact mul_left_cancel (w.norm_eq.trans hv.symm)
  · change (invAlg).multiplier _ = (invAlg).multiplier _
    rw [similitudeOrderedNorm_map (invAlg).multiplier (T := act)
        (S := Units.map (τ).toMonoidHom) (fun _ => rfl),
      similitudeOrderedNorm_map (invAlg).multiplier (T := act)
        (S := Units.map (τ).toMonoidHom) (fun _ => rfl)]
    exact w.multiplier_eq.trans v.multiplier_eq.symm

include hn h in
set_option maxHeartbeats 1300000 in
/-- Translation by a class killed by cyclic extension preserves the actual ordered norm. -/
theorem GramReference.translate (r : GramReference (R := R) (K := K) e σ l)
    (hd : ResolutionDescent k K P L R σ l) {y : (invAlg).similitudes}
    {c u : NormQuotient k K P R} (hy : IsTwistedGramCoordinate r y c)
    (hu : normQuotientMap ι u = 1) :
    ∃ z, IsTwistedGramCoordinate r z (u * c) ∧
      similitudeOrderedNorm act l y = similitudeOrderedNorm act l z := by
  obtain ⟨w, a, ⟨p, _, hp⟩, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective u
  change (QuotientGroup.mk (fixedUnitMap K ι b) : NormQuotient k K P (F)) = 1 at hu
  have he : (QuotientGroup.mk w.parameter : NormQuotient k K P (F)) =
      QuotientGroup.mk (r.parameter * fixedUnitMap K ι (b * a)) := by
    rw [map_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hu, one_mul (QuotientGroup.mk (fixedUnitMap K ι a) : NormQuotient k K P (F)), ← QuotientGroup.mk_mul]
    apply QuotientGroup.eq_iff_div_mem.mpr
    exact ⟨p, by rw [← div_div, ← hp, mul_div_cancel_right]⟩
  obtain ⟨r', hd', hc⟩ := GramReference.change h r hd (b * a) w.parameter he
  have hw : (invAlg).leftGram w.conjugator = fixEmb r'.parameter :=
    w.gram_eq.trans (congrArg (fixEmb) hd'.symm)
  obtain ⟨z, v, h₁, h₂, h₃⟩ := GramReference.exists_point (R := R) (e := e) hn h r' w.conjugator hw
  refine ⟨z, ⟨v, b * a, ?_, QuotientGroup.mk_mul _ b a⟩, orderedNorm_eq_of_conjugator_eq w v h₃⟩
  rw [h₁, h₂]
  exact hc

end Langlands.BaseChange.Unitary.SimilitudeTorus
