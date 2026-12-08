import Langlands.BaseChange.CyclicPrincipalSeriesRowFactorization
import Langlands.BaseChange.CyclicSteinbergRectangularParameters
import Langlands.Representation.Classification.SegmentConstituentCharacterTwistCompatibilityProof
import Langlands.LocalField.PadicResidueNormalization

/-! # The image of the rectangular block reversal -/

noncomputable section

namespace Langlands.BaseChange.CyclicSteinbergReversalImage

open GeneralLinear ValuativeRel Classification Unramified
open CyclicRankOneSegmentHead CyclicPrincipalSeriesRowFactorization
open CyclicSteinbergRectangularParameters CyclicSteinbergParameters CyclicSteinbergWeylSupport
open Conductor.UnramifiedPrincipalSeries (character ord principalSeries IsResidueCardinality residueCardinality_pos)
open Conductor.OrderedUnramifiedProductComparison (data_ord)
open scoped NNReal

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

variable {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q) {m d r : ℕ}

private theorem rowShape_index_cast (h : m + 1 = r * (d + 1)) (i : Fin r) (k : Fin (d + 1)) :
    finCongr h ((rowShape h).index i k) = finProdFinEquiv (i, k) := by
  apply Fin.ext
  change ((rowShape h).indexEquiv ⟨i, k⟩).val = (finProdFinEquiv (i, k)).val
  rw [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp [rowShape, BlockShape.uniform, BlockShape.rankCast, Nat.mul_comm, Nat.add_comm]

private theorem reversal_rowIndex (h : m + 1 = r * (d + 1)) (i : Fin r) (k : Fin (d + 1)) :
    rectangularReversal h ((rowShape h).index i k) = (rowShape h).index i k.rev := by
  apply (finCongr h).injective
  rw [rectangularReversal_apply, rowShape_index_cast, rowShape_index_cast, reverseRows_apply]

private theorem reversal_inv_rowIndex (h : m + 1 = r * (d + 1)) (i : Fin r) (k : Fin (d + 1)) :
    (rectangularReversal h)⁻¹ ((rowShape h).index i k) = (rowShape h).index i k.rev := by
  apply (rectangularReversal h).injective
  change (rectangularReversal h) ((rectangularReversal h).symm ((rowShape h).index i k)) = _
  rw [Equiv.apply_symm_apply, reversal_rowIndex, Fin.rev_rev]

private theorem rowTuple_rectangularParameters (h : m + 1 = r * (d + 1))
    (scale : ℝ) (hs : 0 < scale) (ζ : ℂˣ) (i : Fin r) (k : Fin (d + 1)) :
    (rowTuple h (rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ)
      i k : ℂ) = (ζ : ℂ) ^ i.val * ((scale : ℂ) * (q : ℂ) ^ k.val) := by
  change parameter q scale (ζ : ℂ) (finCongr h ((rowShape h).index i k)) = _
  rw [rowShape_index_cast, parameter, Equiv.symm_apply_apply]
  rfl

include hq in
private theorem cast_residueCardinality : (T).residueCardinality = q := by
  exact ((T).general_residueCardinality_eq).symm.trans hq.symm

include hq in
private theorem shiftedParameter_nat_val (z : ℂˣ) (k : ℕ) :
    (shiftedParameter F z (k : ℝ) : ℂ) = (q : ℂ)⁻¹ ^ k * (z : ℂ) := by
  have h : ((T).normalizedAbsUnits (T).uniformizerUnit : ℝ≥0) = (q : ℝ≥0)⁻¹ := by
    apply NNReal.coe_injective
    change (T).normalizedAbs (T).uniformizer = ((q : ℝ≥0)⁻¹ : ℝ)
    rw [(T).normalizedAbs_uniformizer, cast_residueCardinality F hq, zpow_neg_one]
    rfl
  rw [shiftedParameter, Units.val_mul, coe_realPowerCharacter, h, Real.rpow_natCast]
  simp

private theorem rowTuple_reversal_eq_ascending (h : m + 1 = r * (d + 1))
    (scale : ℝ) (hs : 0 < scale) (ζ a : ℂˣ) (ha : (a : ℂ) = (scale : ℂ) * (q : ℂ) ^ d)
    (i : Fin r) :
    let z := rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ
    rowTuple h (z ∘ ((rectangularReversal h)⁻¹ : Equiv.Perm (Fin (m + 1)))) i =
      ascendingTuple F (ζ ^ i.val * a) d := by
  intro z
  funext k
  apply Units.ext
  change (z ((rectangularReversal h)⁻¹ ((rowShape h).index i k)) : ℂ) = _
  rw [reversal_inv_rowIndex]
  change (rowTuple h z i k.rev : ℂ) = _
  rw [rowTuple_rectangularParameters F hq, ascendingTuple, shiftedParameter_nat_val F hq,
    Units.val_mul, Units.val_pow_eq_pow_val, ha]
  have he : k.rev.val + k.val = d := by simp only [Fin.val_rev]; omega
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (residueCardinality_pos hq).ne'
  have hpow : (q : ℂ) ^ d = (q : ℂ) ^ k.rev.val * (q : ℂ) ^ k.val := by
    simpa only [pow_add] using congrArg (fun n : ℕ => (q : ℂ) ^ n) he.symm
  rw [hpow, inv_pow]
  field_simp

private theorem rowTuple_rectangular_eq_descending (h : m + 1 = r * (d + 1))
    (scale : ℝ) (hs : 0 < scale) (ζ a : ℂˣ) (ha : (a : ℂ) = (scale : ℂ) * (q : ℂ) ^ d)
    (i : Fin r) :
    rowTuple h (rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ) i =
      ascendingTuple F (ζ ^ i.val * a) d ∘ Fin.rev := by
  funext k
  let z := rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ
  have he := congrFun (rowTuple_reversal_eq_ascending F hq h scale hs ζ a ha i) k.rev
  change z ((rectangularReversal h)⁻¹ ((rowShape h).index i k.rev)) =
    ascendingTuple F (ζ ^ i.val * a) d k.rev at he
  rw [reversal_inv_rowIndex, Fin.rev_rev] at he
  exact he

/-- The determinant twist of the row segment head, transported to the row rank. -/
abbrev twistedHead (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((d + 1) * 1) F.Carrier))
    (ζ : ℂˣ) : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (d + 1) F.Carrier) :=
  (Derivative.generalLinearRankCast T (Nat.mul_one (d + 1))).obj
    (J.twist ((T).determinantUnramifiedCharacter ((d + 1) * 1) ζ)
      ((T).isOpen_ker_determinantUnramifiedCharacter ((d + 1) * 1) ζ))

private theorem character_eq_canonical (a : ℂˣ) (x : F.Carrierˣ) :
    (T).unramifiedCharacter a x = character hϖ a x := by
  change a ^ (T).ord x = a ^ ord hϖ x
  exact congrArg (fun k : ℤ => a ^ k) (data_ord hϖ x)

set_option backward.isDefEq.respectTransparency false in
private theorem twistedHead_hasSurjectionEmbedding
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1)) (a ζ : ℂˣ)
    (e : A.obj ≃ₗ[ℂ] ℂ)
    (hA : ∀ g x, A.obj.representation g x = (character hϖ a (determinant g) : ℂ) • x)
    (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((d + 1) * 1) F.Carrier))
    (hJ : (T).IsSegmentHead (segment F A d) J) :
    HasSurjectionEmbedding (principalSeries hϖ d hq (ascendingTuple F (ζ * a) d))
      (twistedHead F J ζ).representation
      (principalSeries hϖ d hq (ascendingTuple F (ζ * a) d ∘ Fin.rev)) := by
  let χ := (T).unramifiedCharacter ζ
  let hχ := (T).isOpen_ker_determinantUnramifiedCharacter 1 ζ
  let A' := A.twist (χ.comp determinant) hχ (ker_determinant_le_ker_comp χ)
  let J' := J.twist (χ.comp determinant)
    ((T).isOpen_ker_determinantUnramifiedCharacter ((d + 1) * 1) ζ)
  have hJ' : (T).IsSegmentHead (segment F A' d) J' :=
    ((segmentConstituentCharacterTwistCompatibility.{u, max u v} F T
      (segment F A d) χ hχ ((T).isOpen_ker_determinantUnramifiedCharacter ((d + 1) * 1) ζ) J).2.1).mp hJ
  have hA' (g : GeneralLinear 1 F.Carrier) (x : A'.obj) :
      A'.obj.representation g x = (character hϖ (ζ * a) (determinant g) : ℂ) • x := by
    change ((T).unramifiedCharacter ζ (determinant g) : ℂ) • A.obj.representation g x = _
    rw [hA, smul_smul, character_eq_canonical F hϖ]
    simp [Conductor.UnramifiedPrincipalSeries.character_apply, mul_zpow]
  exact exists_segment_head_maps F hϖ hq A' (ζ * a) e hA' J' hJ'

private theorem nontrivial_cast {a b : ℕ} (h : a = b)
    (A : SmoothRep.{0, u, max u v} ℂ (GeneralLinear a F.Carrier)) (hA : Nontrivial A) :
    Nontrivial ((Derivative.generalLinearRankCast T h).obj A) := by
  subst b
  exact hA

private theorem nontrivial_twistedHead
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1))
    (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((d + 1) * 1) F.Carrier))
    (hJ : (T).IsSegmentHead (segment F A d) J) (ζ : ℂˣ) : Nontrivial (twistedHead F J ζ) := by
  obtain ⟨hirr, -⟩ := ((T).isSegmentHead_iff (segment F A d) J A rfl).mp hJ
  let := hirr
  have hN : Nontrivial J := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear ((d + 1) * 1) F.Carrier))
    J.representation.asModule
  exact nontrivial_cast F _ _ hN

private theorem row_image_of_eq (h : m + 1 = r * (d + 1)) (x y : Fin (m + 1) → ℂˣ)
    (w : Equiv.Perm (Fin (m + 1))) (hxy : y = x ∘ w) (hx : Function.Injective x)
    (Y : Fin r → SmoothRep.{0, u, max u v} ℂ (GeneralLinear (d + 1) F.Carrier))
    (hY : ∀ i, Nontrivial (Y i))
    (hrow : ∀ i, HasSurjectionEmbedding (principalSeries hϖ d hq (rowTuple h x i))
      (Y i).representation (principalSeries hϖ d hq (rowTuple h y i)))
    (S : (principalSeries hϖ m hq x).IntertwiningMap (principalSeries hϖ m hq y)) (hS : S ≠ 0) :
    Nonempty (S.range.toRepresentation.Equiv ((T).normalizedProductInduced (rowShape h)
      (fun i => (Y i).representation))) := by
  subst y
  exact cyclicPrincipalSeriesRowFactorization p F hϖ hq h x hx w Y hY hrow S hS

private theorem hasSurjectionEmbedding_of_tuple_eq {x x' y y' : Fin (d + 1) → ℂˣ}
    (hx : x = x') (hy : y = y')
    (Y : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (d + 1) F.Carrier))
    (hY : HasSurjectionEmbedding (principalSeries hϖ d hq x') Y.representation
      (principalSeries hϖ d hq y')) :
    HasSurjectionEmbedding (principalSeries hϖ d hq x) Y.representation
      (principalSeries hϖ d hq y) := by
  subst x' y'
  exact hY

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The rectangular reversal image is the induction of the determinant twists of
one rank-one segment head, with one twist per row. -/
theorem nonempty_image_equiv_twistedHeads (h : m + 1 = r * (d + 1)) (scale : ℝ) (hs : 0 < scale)
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1)) (a : ℂˣ)
    (ha : (a : ℂ) = (scale : ℂ) * (q : ℂ) ^ d) (e : A.obj ≃ₗ[ℂ] ℂ)
    (hA : ∀ g x, A.obj.representation g x = (character hϖ a (determinant g) : ℂ) • x)
    (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((d + 1) * 1) F.Carrier))
    (hJ : (T).IsSegmentHead (segment F A d) J) :
    let z := rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ
    let w := rectangularReversal h
    ∀ (S : (principalSeries hϖ m hq (z ∘ (w⁻¹ : Equiv.Perm (Fin (m + 1))))).IntertwiningMap
      (principalSeries hϖ m hq z)), S ≠ 0 →
        Nonempty (S.range.toRepresentation.Equiv ((T).normalizedProductInduced (rowShape h)
          (fun i => (twistedHead F J (ζ ^ i.val)).representation))) := by
  intro z w S hS
  let x := z ∘ (w⁻¹ : Equiv.Perm (Fin (m + 1)))
  have hxz : x ∘ w = z := by funext i; exact congrArg z (w.symm_apply_apply i)
  have hqNat : 1 < q := by
    change q = LocalField.residueCardinality F.Carrier at hq
    rw [hq]
    exact LocalField.residueCardinality_gt_one F.Carrier
  have hqgt : (1 : ℝ) < q := by exact_mod_cast hqNat
  have hx : Function.Injective x :=
    (rectangularParameters_injective h hqgt hs hζ).comp (Equiv.injective w.symm)
  let Y (i : Fin r) := twistedHead F J (ζ ^ i.val)
  have hY (i : Fin r) : Nontrivial (Y i) := nontrivial_twistedHead F A J hJ _
  have hrows (i : Fin r) : HasSurjectionEmbedding (principalSeries hϖ d hq (rowTuple h x i))
      (Y i).representation (principalSeries hϖ d hq (rowTuple h z i)) :=
    hasSurjectionEmbedding_of_tuple_eq F hϖ hq
      (rowTuple_reversal_eq_ascending F hq h scale hs ζ a ha i)
      (rowTuple_rectangular_eq_descending F hq h scale hs ζ a ha i)
      (Y i) (twistedHead_hasSurjectionEmbedding F hϖ hq A a (ζ ^ i.val) e hA J hJ)
  exact row_image_of_eq F hϖ hq h x z w hxz.symm hx Y hY hrows S hS

end Langlands.BaseChange.CyclicSteinbergReversalImage

namespace Langlands.BaseChange

open GeneralLinear Unramified ValuativeRel CyclicRankOneSegmentHead
open CyclicSteinbergRectangularParameters CyclicPrincipalSeriesRowFactorization
open CyclicSteinbergReversalImage
open Conductor.UnramifiedPrincipalSeries (character principalSeries IsResidueCardinality residueCardinality_pos)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

/-- The image of any nonzero rectangular reversal map is the normalized product
of the indicated determinant twists of one rank-one segment head. -/
def CyclicSteinbergReversalImageStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) {m d r : ℕ}
    {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)
    (h : m + 1 = r * (d + 1)) (scale : ℝ) (hs : 0 < scale)
    (ζ : ℂˣ) (_hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (A : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1)) (a : ℂˣ)
    (_ha : (a : ℂ) = (scale : ℂ) * (q : ℂ) ^ d) (_e : A.obj ≃ₗ[ℂ] ℂ)
    (_hA : ∀ g x, A.obj.representation g x = (character hϖ a (determinant g) : ℂ) • x)
    (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((d + 1) * 1) F.Carrier))
    (_hJ : F.canonicalTopologicalData.IsSegmentHead (segment F A d) J),
    let z := rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ
    let w := rectangularReversal h
    ∀ (S : (principalSeries hϖ m hq (z ∘ (w⁻¹ : Equiv.Perm (Fin (m + 1))))).IntertwiningMap
      (principalSeries hϖ m hq z)), S ≠ 0 →
        Nonempty (S.range.toRepresentation.Equiv (F.canonicalTopologicalData.normalizedProductInduced
          (rowShape h) (fun i => (twistedHead F J (ζ ^ i.val)).representation)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem cyclicSteinbergReversalImage : CyclicSteinbergReversalImageStatement.{u, v} := by
  intro p hp F m d r ϖ hϖ q hq h scale hs ζ hζ A a ha e hA J hJ
  exact nonempty_image_equiv_twistedHeads F hϖ hq h scale hs ζ hζ A a ha e hA J hJ

end Langlands.BaseChange
