import Langlands.BaseChange.Unitary.SimilitudeTwistedGramRealization
import Langlands.Shimura.Unitary.SimilitudeExtendedGramFactorProof

/-! # Rational realization of twisted Gram coordinates -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Global Langlands.TraceFormula
open Langlands.GroupScheme.SU3Root (conjugation)
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B R S L : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Field L] [Algebra k L] {s : AlgebraInvolution k B} {g : s.similitudes}
  {e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g} {σ : L ≃ₐ[k] L} {l : ℕ}

private theorem coeff_scalar (f : R →ₐ[k] S) (c : Rˣ) :
    coefficientUnits (B := B) f (AlgebraInvolution.scalarUnits c) =
      AlgebraInvolution.scalarUnits (Units.map f.toMonoidHom c) := by
  apply Units.ext
  rfl

private theorem fixed_rid (b : (FixedAlgebra k K (L ⊗[k] k))ˣ) :
    fixedUnitMap K (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] k)
      (fixedUnitMap K ((Algebra.TensorProduct.rid k L L).toAlgHom.restrictScalars k) b) = b := by
  let E := (Algebra.TensorProduct.rid k L L).restrictScalars k
  apply Units.ext
  change fixedMap K E.symm.toAlgHom (fixedMap K E.toAlgHom b.val) = b.val
  rw [← AlgHom.comp_apply, ← fixedMap_comp, AlgEquiv.symm_comp, fixedMap_id]
  rfl

variable [FiniteDimensional K P]
local notation "ι" => cyclicInclusion k L R
local notation "F" => L ⊗[k] R

private theorem parameter_class {r : GramReference (R := R) (K := K) e σ l}
    {y : (s.baseChange (F)).similitudes} {a : (FixedAlgebra k K R)ˣ}
    (hy : IsTwistedGramCoordinate r y (QuotientGroup.mk a)) :
    ∃ (w : TwistedGramWitness (R := R) (K := K) e σ l y),
      (QuotientGroup.mk (r.parameter * fixedUnitMap K ι a) : NormQuotient k K P (F)) =
        QuotientGroup.mk w.parameter := by
  obtain ⟨w, a', ⟨p, _, hp⟩, ha⟩ := hy
  refine ⟨w, ?_⟩
  have he := congrArg (normQuotientMap (P := P) ι) ha
  change QuotientGroup.mk (fixedUnitMap K ι a') = QuotientGroup.mk (fixedUnitMap K ι a) at he
  rw [QuotientGroup.mk_mul, ← he, ← QuotientGroup.mk_mul, eq_comm]
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨p, ?_⟩
  rw [← div_div, ← hp, mul_div_cancel_right]

variable {M : Type} [NumberField k] [NumberField L] [FiniteDimensional k L]
  [Field M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Algebra M B] [IsScalarTower k M B] [FiniteDimensional M B]
  [Algebra.IsCentral M B] [IsSimpleRing B]
  [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]
  (hs : ∀ a : M, s (algebraMap M B a) = algebraMap M B (conjugation k M a))
  (hf : IsField (L ⊗[k] M))
  (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)

local notation "U" => L ⊗[k] k
local notation "V" => L ⊗[k] Adeles k
local notation "j" => Algebra.ofId k (Adeles k)
local notation "φ" => tensorMap k L j
local notation "i" => (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] k)

omit [FiniteDimensional K P] in
include hs hf hn in
set_option maxHeartbeats 900000 in
private theorem lift_scaled (b : (FixedAlgebra k K (U))ˣ)
    (hl : ∃ (w : ((V) ⊗[k] B)ˣ) (a : (V)ˣ),
      gramFixedUnits e (fixedUnitMap K φ b) =
        (s.baseChange (V)).leftGram w * AlgebraInvolution.scalarUnits a) :
    ∃ (x : ((U) ⊗[k] B)ˣ) (c : (U)ˣ), gramFixedUnits e b =
      (s.baseChange (U)).leftGram x * AlgebraInvolution.scalarUnits c := by
  let d := fixedUnitMap K ((Algebra.TensorProduct.rid k L L).toAlgHom.restrictScalars k) b
  have hd : fixedUnitMap K i d = b := fixed_rid b
  let u := gramFixedUnits e d
  have hu : s.baseChange L u.val = u.val := congrArg Units.val (gramFixedUnits_symmetric e hn d)
  have h := AlgebraInvolution.extendedGramFactor k M L B s hs hf u hu
  have hi : (φ).comp i = (Algebra.TensorProduct.includeLeft : L →ₐ[k] V) := by
    ext x
    simp [tensorMap]
  obtain ⟨x, c, hc⟩ := h (by
    obtain ⟨w, a, ha⟩ := hl
    refine ⟨w, a, ?_⟩
    dsimp only [u]
    rw [← hi]
    change Units.map (Algebra.TensorProduct.map ((φ).comp i) (AlgHom.id k B)).toMonoidHom
      (gramFixedUnits e d) = _
    rw [gramFixedUnits_naturality, fixedMap_comp]
    change gramFixedUnits e (fixedUnitMap K φ (fixedUnitMap K i d)) = _
    rw [hd, ha])
  refine ⟨coefficientUnits i x, Units.map (i).toMonoidHom c, ?_⟩
  rw [← hd, ← gramFixedUnits_naturality]
  change coefficientUnits i u = _
  rw [hc, map_mul, coefficientUnits_leftGram, coeff_scalar]

include hs hf hn in
set_option maxHeartbeats 1300000 in
/-- A rational coordinate realized adelically has a rational twisted representative. -/
theorem GramReference.realize_rational (h : IsCyclicAlgebra σ l)
    (r : GramReference (R := k) (K := K) e σ l)
    (hd : ResolutionDescent k K P L k σ l) (q : NormQuotient k K P k)
    {z : (s.baseChange (V)).similitudes}
    (hz : IsTwistedGramCoordinate (r.map j) z (normQuotientMap j q)) :
    ∃ y, IsTwistedGramCoordinate r y q := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  let b := r.parameter * fixedUnitMap K (cyclicInclusion k L k) a
  obtain ⟨w, hw⟩ := parameter_class (a := fixedUnitMap K j a) hz
  have hcomm : (φ).comp (cyclicInclusion k L k) = (cyclicInclusion k L (Adeles k)).comp j := by
    ext
  have he : fixedUnitMap K φ (fixedUnitMap K (cyclicInclusion k L k) a) =
      fixedUnitMap K (cyclicInclusion k L (Adeles k)) (fixedUnitMap K j a) := by
    apply Units.ext
    change fixedMap K φ (fixedMap K (cyclicInclusion k L k) a.val) =
      fixedMap K (cyclicInclusion k L (Adeles k)) (fixedMap K j a.val)
    rw [← AlgHom.comp_apply, ← fixedMap_comp, hcomm, fixedMap_comp]
    rfl
  have hb : (QuotientGroup.mk (fixedUnitMap K φ b) : NormQuotient k K P (V)) =
      QuotientGroup.mk w.parameter := by
    dsimp only [b]
    rw [map_mul, he]
    exact hw
  obtain ⟨x, c, hc⟩ := lift_scaled hs hf hn b
    (exists_scaledGram_of_normQuotient_eq e hn w.conjugator w.gram_eq.symm hb)
  refine GramReference.realize hn h r hd a (b * scalarUnits c⁻¹) x ?_ ?_
  · rw [map_mul, gramFixedUnits_scalar, hc, mul_assoc, map_inv, mul_inv_cancel, mul_one]
  · apply QuotientGroup.eq_iff_div_mem.mpr
    refine ⟨(1, c), ?_⟩
    change _ = (b * scalarUnits c⁻¹) / b
    simp [mul_comm b, div_eq_mul_inv]

end Langlands.BaseChange.Unitary.SimilitudeTorus
