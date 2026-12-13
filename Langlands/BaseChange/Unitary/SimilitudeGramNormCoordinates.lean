import Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesProof
import Langlands.BaseChange.Unitary.SimilitudeTorusCohomology
import Langlands.ClassFieldTheory.Global.QuadraticTensorUnitConjugation
import Langlands.Geometry.Building.SU3Regression.CentralizerNormValues
import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints
import Langlands.Shimura.Unitary.SimilitudeGramConjugacy

/-! # Norm coordinates for the ordinary Gram parameter -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open Langlands.Algebra (tensorNorm tensorNormUnits)
open Langlands.CentralSimple
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro
open Langlands.GroupScheme.Quaternionic (FirstKindInvolution)
open Langlands.GroupScheme.SU3Root (conjugation)

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

universe u

section GramConjugators

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]
  (s : Langlands.Shimura.AlgebraInvolution R A)

/-- An algebra conjugator between similitudes of equal multiplier has
centralizing Gram and recovers the conjugate by the Gram construction. -/
theorem exists_gram_conjugate {g g' : s.similitudes} {x : Aˣ}
    (hx : x⁻¹ * s.underlyingUnit g * x = s.underlyingUnit g')
    (hc : s.multiplier g' = s.multiplier g) :
    ∃ hg : Commute (s.leftGram x) (s.underlyingUnit g),
      s.conjugateByWithGram g x hg = g' := by
  let τ : FirstKindInvolution R A := ⟨s.linear, s.map_one, s.map_mul, s.involutive⟩
  have rightEq (p : s.similitudes) :
      τ (s.underlyingUnit p : A) * s.underlyingUnit p = algebraMap R A (s.multiplier p).val := by
    let b := s.underlyingUnit p
    let c : Aˣ := Langlands.Shimura.AlgebraInvolution.scalarUnits (s.multiplier p)
    have h : b * s.units b = c := (s.mem_similitudes_iff_units _).mp p.property
    have h' : s.units b * b = c := by
      calc
        s.units b * b = b⁻¹ * (b * s.units b) * b := by group
        _ = c := by
          rw [h, mul_assoc, (Langlands.Shimura.AlgebraInvolution.scalarUnits_commute _ b).eq,
            ← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg Units.val h'
  have hg : Commute (s.leftGram x) (s.underlyingUnit g) := by
    apply Units.ext
    exact commute_mul_involution_of_similitude τ (algebraMap R A (s.multiplier g).val)
      ((s.multiplier g).isUnit.map (algebraMap R A)) (Algebra.commutes _)
      (s.underlyingUnit g) x (s.underlyingUnit g')
      (congrArg Units.val hx.symm) (rightEq g) (by rw [rightEq, hc])
  exact ⟨hg, Subtype.ext (Prod.ext hx hc.symm)⟩

end GramConjugators

section Centralizer

variable {k K P A R : Type u} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring A] [Algebra k A] [CommRing R] [Algebra k R]
  {s : Langlands.Shimura.AlgebraInvolution k A} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)

local notation "S" => FixedAlgebra k K R
local notation "T" => CentralizerAlgebra k K P R
local notation "J" => Algebra.TensorProduct.includeRight (R := K) (A := P) (B := S)

private def centralizerTensorEquiv :
    T ≃ₐ[k] R ⊗[k] s.similitudeCentralizerAlgebra g :=
  ((Algebra.TensorProduct.cancelBaseChange k K K P R).restrictScalars k).trans
    ((Algebra.TensorProduct.comm k P R).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R) e))

/-- The extended quadratic centralizer embedded in the ambient algebra. -/
def gramCentralizerInclusion : T →ₐ[k] R ⊗[k] A :=
  ((s.similitudeCentralizerInclusion g R).restrictScalars k).comp
    (centralizerTensorEquiv e).toAlgHom

@[simp]
theorem gramCentralizerInclusion_tmul (p : P) (a : K) (r : R) :
    gramCentralizerInclusion e (p ⊗ₜ[K] (a ⊗ₜ[k] r)) =
      r ⊗ₜ[k] (e (p * algebraMap K P a)).val := by
  change r ⊗ₜ[k] (e ((a • p : P))).val = _
  rw [Algebra.smul_def, mul_comm]

/-- Units of the extended quadratic algebra give the full ordinary centralizer
of the underlying unit. -/
def gramCentralizerUnits :
    Tˣ ≃* Subgroup.centralizer ({extendUnit R (s.underlyingUnit g)} : Set (R ⊗[k] A)ˣ) :=
  (Units.mapEquiv (centralizerTensorEquiv (K := K) (R := R) e).toMulEquiv).trans
    (baseChangeElementCentralizerUnits R (s.underlyingUnit g))

@[simp]
theorem gramCentralizerUnits_val (b : Tˣ) :
    (gramCentralizerUnits (K := K) (R := R) e b).val =
      Units.map (gramCentralizerInclusion (K := K) (R := R) e).toMonoidHom b := by
  rw [gramCentralizerUnits, MulEquiv.trans_apply, baseChangeElementCentralizerUnits_val]
  rfl

theorem gramCentralizerInclusion_injective :
    Function.Injective (gramCentralizerInclusion (K := K) (R := R) e) :=
  (s.similitudeCentralizerInclusion_injective g R).comp
    (centralizerTensorEquiv (K := K) (R := R) e).injective

private theorem gramCentralizerInclusion_scalar (r : R) :
    gramCentralizerInclusion e (J ((1 : K) ⊗ₜ[k] r)) = algebraMap R (R ⊗[k] A) r := by
  change gramCentralizerInclusion e ((1 : P) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] r)) = _
  rw [gramCentralizerInclusion_tmul, map_one, mul_one, map_one]
  rfl

/-- Inclusion of the units in the involution-fixed algebra. -/
def gramFixedUnits : Sˣ →* (R ⊗[k] A)ˣ :=
  Units.map ((gramCentralizerInclusion (K := K) (R := R) e).comp
    ((J).restrictScalars k)).toMonoidHom

private theorem gramFixedUnits_eq_centralizer (a : Sˣ) :
    gramFixedUnits e a =
      (gramCentralizerUnits (K := K) (R := R) e (Units.map (J).toMonoidHom a)).val := by
  rw [gramCentralizerUnits_val]
  rfl

/-- Every fixed-algebra unit commutes with the extended rational parameter. -/
theorem gramFixedUnits_commute (a : Sˣ) :
    Commute (gramFixedUnits e a) (extendUnit R (s.underlyingUnit g)) := by
  rw [gramFixedUnits_eq_centralizer]
  exact Subgroup.mem_centralizer_singleton_iff.mp
    (gramCentralizerUnits (K := K) (R := R) e (Units.map (J).toMonoidHom a)).property

theorem gramFixedUnits_injective :
    Function.Injective (gramFixedUnits (K := K) (R := R) e) := by
  intro a b hab
  apply Units.ext
  apply Algebra.TensorProduct.includeRight_injective (A := P) (algebraMap K P).injective
  exact gramCentralizerInclusion_injective (K := K) (R := R) e (congrArg Units.val hab)

@[simp]
theorem gramFixedUnits_scalar (c : Rˣ) :
    gramFixedUnits (K := K) (R := R) e (scalarUnits c) =
      Langlands.Shimura.AlgebraInvolution.scalarUnits c := by
  apply Units.ext
  exact gramCentralizerInclusion_scalar e c.val

/-- The fixed-algebra inclusion on units commutes with change of coefficients. -/
theorem gramFixedUnits_naturality {R' : Type u} [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (a : Sˣ) :
    Units.map (Algebra.TensorProduct.map f (AlgHom.id k A)).toMonoidHom
        (gramFixedUnits e a) =
      gramFixedUnits e (Units.map (fixedMap K f).toMonoidHom a) := by
  let inclusion (B : Type u) [CommRing B] [Algebra k B] :=
    (gramCentralizerInclusion (K := K) (R := B) e).comp
      ((Algebra.TensorProduct.includeRight (R := K) (A := P)
        (B := FixedAlgebra k K B)).restrictScalars k)
  have h : (Algebra.TensorProduct.map f (AlgHom.id k A)).comp (inclusion R) =
      (inclusion R').comp ((fixedMap K f).restrictScalars k) := by
    apply AlgHom.ext
    intro b
    induction b using TensorProduct.inductionOn with
    | tmul p r =>
        change Algebra.TensorProduct.map f (AlgHom.id k A)
            (gramCentralizerInclusion e ((1 : P) ⊗ₜ[K] (p ⊗ₜ[k] r))) =
          gramCentralizerInclusion e ((1 : P) ⊗ₜ[K] (p ⊗ₜ[k] f r))
        simp only [gramCentralizerInclusion_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    | add b₁ b₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  exact Units.ext (DFunLike.congr_fun h a.val)

section Quadratic

variable [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]

omit [Algebra k K] [IsScalarTower k K P] in
private theorem gramCentralizerInvolution
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (p : P) :
    s (e p).val = (e (conjugation K P p)).val := by
  by_cases hp : p = 0
  · simp [hp, s.apply_zero]
  · have hu : IsUnit (e p).val := (isUnit_iff_ne_zero.mpr hp).map
      ((Subalgebra.val _).comp e.toAlgHom)
    apply hu.mul_right_cancel
    rw [hn, Langlands.GroupScheme.HermitianRoot.SchemeModel.algebraMap_norm_eq_mul_conjugation,
      mul_comm p, map_mul]
    rfl

/-- On the extended commutative centralizer the ambient involution is the
quadratic automorphism on the first tensor factor. -/
theorem gramCentralizerInclusion_involution
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (b : T) :
    (s.baseChange R) (gramCentralizerInclusion e b) =
      gramCentralizerInclusion e (quadraticTensorConjugation b) := by
  induction b using TensorProduct.inductionOn with
  | tmul p a =>
    induction a using TensorProduct.inductionOn with
    | tmul a r =>
      rw [quadraticTensorConjugation_tmul, gramCentralizerInclusion_tmul,
        gramCentralizerInclusion_tmul, Langlands.Shimura.AlgebraInvolution.baseChange_tmul,
        gramCentralizerInvolution e hn, map_mul (conjugation K P), AlgEquiv.commutes]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | add b c hb hc => simp only [map_add, hb, hc]

/-- The images of fixed-algebra units are symmetric for the extended involution. -/
theorem gramFixedUnits_symmetric
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (a : Sˣ) :
    (s.baseChange R).units (gramFixedUnits e a) = gramFixedUnits e a := by
  apply Units.ext
  change (s.baseChange R) (gramCentralizerInclusion e ((1 : P) ⊗ₜ[K] a.val)) =
    gramCentralizerInclusion e ((1 : P) ⊗ₜ[K] a.val)
  rw [gramCentralizerInclusion_involution e hn, quadraticTensorConjugation_tmul, map_one]

/-- A centralizer unit has Gram given by its determinant norm to the fixed
algebra. -/
theorem gramCentralizerUnits_gram
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (b : Tˣ) :
    (s.baseChange R).leftGram (gramCentralizerUnits (K := K) (R := R) e b).val =
      gramFixedUnits (K := K) (R := R) e (tensorNormUnits K P S b) := by
  apply Units.ext
  rw [gramCentralizerUnits_val]
  change gramCentralizerInclusion e b.val *
    (s.baseChange R) (gramCentralizerInclusion e b.val) =
      gramCentralizerInclusion e (J (tensorNorm K P S b.val))
  rw [gramCentralizerInclusion_involution e hn, ← map_mul, includeRight_tensorNorm_quadratic]

section Fixed

variable [CharZero k]

omit [Algebra k P] [IsScalarTower k K P] in
private theorem exists_tensorFixed_preimage (b : T) (hb : quadraticTensorConjugation b = b) :
    ∃ a : S, J a = b := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  let u := Units.mk0 (2 : K) two_ne_zero
  let j : S →ₐ[K] T := J
  let N := tensorNorm K P S
  have ht : j (N (b + 1) - N b - 1) = 2 * b := by
    change J (tensorNorm K P S (b + 1) - tensorNorm K P S b - 1) = _
    simp only [map_sub, map_one, includeRight_tensorNorm_quadratic, map_add, hb]
    ring
  refine ⟨algebraMap K S (u⁻¹ : Kˣ).val * (N (b + 1) - N b - 1), ?_⟩
  change j (algebraMap K S (u⁻¹ : Kˣ).val * (N (b + 1) - N b - 1)) = _
  rw [map_mul, AlgHom.commutes, ht, ← mul_assoc]
  have hu : algebraMap K T (u⁻¹ : Kˣ).val * 2 = 1 := by
    rw [← map_ofNat (algebraMap K T) 2, ← map_mul]
    change algebraMap K T ((u⁻¹ : Kˣ).val * u.val) = 1
    rw [Units.inv_mul, map_one]
  rw [hu, one_mul]

omit [Algebra k P] [IsScalarTower k K P] in
private theorem exists_tensorFixedUnit_preimage (b : Tˣ)
    (hb : quadraticTensorUnitConjugation b = b) :
    ∃ a : Sˣ, Units.map (J).toMonoidHom a = b := by
  have hi : quadraticTensorUnitConjugation b⁻¹ = b⁻¹ := by rw [map_inv, hb]
  obtain ⟨a, ha⟩ := exists_tensorFixed_preimage (k := k) (K := K) (P := P) (R := R)
    b.val (congrArg Units.val hb)
  obtain ⟨a', ha'⟩ := exists_tensorFixed_preimage (k := k) (K := K) (P := P) (R := R)
    b⁻¹.val (congrArg Units.val hi)
  have hinj : Function.Injective (J : S →ₐ[K] T) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K P).injective
  refine ⟨⟨a, a', hinj ?_, hinj ?_⟩, Units.ext ha⟩
  · rw [map_mul, ha, ha', map_one, Units.mul_inv]
  · rw [map_mul, ha, ha', map_one, Units.inv_mul]

/-- A Gram commuting with the underlying similitude is the image of a
unit in the fixed tensor algebra. -/
theorem exists_gramFixedParameter
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (x : (R ⊗[k] A)ˣ)
    (hx : Commute ((s.baseChange R).leftGram x) (extendUnit R (s.underlyingUnit g))) :
    ∃ a : Sˣ, gramFixedUnits e a = (s.baseChange R).leftGram x := by
  let E := gramCentralizerUnits (K := K) (R := R) e
  let y := (s.baseChange R).leftGram x
  let b := E.symm ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr hx.eq⟩
  have hb : (E b).val = y := congrArg Subtype.val (E.apply_symm_apply _)
  have hby : Units.map (gramCentralizerInclusion (K := K) (R := R) e).toMonoidHom b = y :=
    (gramCentralizerUnits_val e b).symm.trans hb
  have hfix : quadraticTensorUnitConjugation b = b := by
    apply Units.ext
    apply gramCentralizerInclusion_injective (K := K) (R := R) e
    change gramCentralizerInclusion e (quadraticTensorConjugation b.val) =
      gramCentralizerInclusion e b.val
    rw [← gramCentralizerInclusion_involution e hn]
    have h := congrArg Units.val hby
    change gramCentralizerInclusion e b.val = y.val at h
    rw [h]
    exact congrArg Units.val ((s.baseChange R).units_leftGram x)
  obtain ⟨a, ha⟩ := exists_tensorFixedUnit_preimage b hfix
  refine ⟨a, ?_⟩
  change Units.map (gramCentralizerInclusion (K := K) (R := R) e).toMonoidHom
    (Units.map (J).toMonoidHom a) = _
  rw [ha, hby]

end Fixed

end Quadratic

end Centralizer

section Conjugacy

variable {k K P A R : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring A] [Algebra k A] [CommRing R] [Algebra k R]
  {s : Langlands.Shimura.AlgebraInvolution k A} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)
  [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]

local notation "S" => FixedAlgebra k K R

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Conjugacy of two points obtained by the Gram construction is equality of
their parameters modulo determinant norms and scalars. -/
theorem isConj_gram_iff_normQuotient [FiniteDimensional K P]
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    {x y : (R ⊗[k] A)ˣ}
    (hx : Commute ((s.baseChange R).leftGram x) ((s.baseChange R).underlyingUnit (s.diagonalPoints R g)))
    (hy : Commute ((s.baseChange R).leftGram y) ((s.baseChange R).underlyingUnit (s.diagonalPoints R g)))
    {a b : Sˣ}
    (ha : gramFixedUnits (K := K) (R := R) e a = (s.baseChange R).leftGram x)
    (hb : gramFixedUnits (K := K) (R := R) e b = (s.baseChange R).leftGram y) :
    IsConj (α := (s.baseChange R).similitudes)
      ((s.baseChange R).conjugateByWithGram (s.diagonalPoints R g) x hx)
      ((s.baseChange R).conjugateByWithGram (s.diagonalPoints R g) y hy) ↔
      (QuotientGroup.mk b : NormQuotient k K P R) = QuotientGroup.mk a := by
  let t := s.baseChange R
  let gR := s.diagonalPoints R g
  let E := gramCentralizerUnits (K := K) (R := R) e
  let I := gramFixedUnits (K := K) (R := R) e
  let N := tensorNormUnits K P S
  have hcomm (z w : (R ⊗[k] A)ˣ) (hz : Commute z (t.underlyingUnit gR))
      (hw : Commute w (t.underlyingUnit gR)) : Commute z w := by
    obtain ⟨p, hp⟩ := E.surjective ⟨z, Subgroup.mem_centralizer_singleton_iff.mpr hz.eq⟩
    obtain ⟨q, hq⟩ := E.surjective ⟨w, Subgroup.mem_centralizer_singleton_iff.mpr hw.eq⟩
    have hpz : (E p).val = z := congrArg Subtype.val hp
    have hqw : (E q).val = w := congrArg Subtype.val hq
    rw [← hpz, ← hqw]
    exact (Commute.all p q).map ((Subgroup.subtype _).comp E.toMonoidHom)
  rw [t.isConj_conjugateByWithGram_iff_mul_norm gR hcomm, QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨c, z, hz, heq⟩
    obtain ⟨p, hp⟩ := E.surjective ⟨z, Subgroup.mem_centralizer_singleton_iff.mpr hz.eq⟩
    have hpz : (E p).val = z := congrArg Subtype.val hp
    have hn' : t.leftGram z = I (N p) := by
      rw [← hpz]
      exact gramCentralizerUnits_gram e hn p
    have hab : b = scalarUnits c * (a * N p) := by
      apply gramFixedUnits_injective (K := K) (R := R) e
      change I b = I (scalarUnits c * (a * N p))
      rw [map_mul, map_mul, gramFixedUnits_scalar, ha, hb, ← hn']
      exact heq
    refine ⟨(p, c⁻¹), ?_⟩
    rw [resolution_apply, map_inv, div_inv_eq_mul, hab, div_eq_mul_inv]
    change N p * scalarUnits c = (scalarUnits c * (a * N p)) * a⁻¹
    calc
      _ = (N p * scalarUnits c) * (a * a⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = _ := by ac_rfl
  · rintro ⟨⟨p, c⟩, hp⟩
    have hab : b = scalarUnits c⁻¹ * (a * N p) := by
      calc
        b = (b / a) * a := (div_mul_cancel b a).symm
        _ = (N p / scalarUnits c) * a := by rw [← hp, resolution_apply]
        _ = _ := by
          rw [map_inv, div_eq_mul_inv]
          ac_rfl
    refine ⟨c⁻¹, (E p).val, Subgroup.mem_centralizer_singleton_iff.mp (E p).property, ?_⟩
    rw [← ha, ← hb, gramCentralizerUnits_gram e hn, hab, map_mul, map_mul, gramFixedUnits_scalar]

/-- If two parameters agree modulo norms and scalars, a Gram factorization of
one gives a factorization of the other up to a scalar. -/
theorem exists_scaledGram_of_normQuotient_eq [FiniteDimensional K P]
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (x : (R ⊗[k] A)ˣ) {a b : Sˣ}
    (ha : gramFixedUnits e a = (s.baseChange R).leftGram x)
    (hab : (QuotientGroup.mk b : NormQuotient k K P R) = QuotientGroup.mk a) :
    ∃ (y : (R ⊗[k] A)ˣ) (c : Rˣ),
      gramFixedUnits e b = (s.baseChange R).leftGram y *
        Langlands.Shimura.AlgebraInvolution.scalarUnits c := by
  let t := s.baseChange R
  let E := gramCentralizerUnits (K := K) (R := R) e
  let I := gramFixedUnits (K := K) (R := R) e
  let N := tensorNormUnits K P S
  obtain ⟨⟨p, c⟩, hp⟩ := QuotientGroup.eq_iff_div_mem.mp hab
  have hb : b = a * N p * scalarUnits c⁻¹ := by
    calc
      b = (b / a) * a := (div_mul_cancel b a).symm
      _ = (N p / scalarUnits c) * a := by rw [← hp, resolution_apply]
      _ = _ := by
        rw [map_inv, div_eq_mul_inv]
        ac_rfl
  let v := (E p).val
  have hv : Commute v (I a) := by
    rw [gramFixedUnits_eq_centralizer]
    exact (Commute.all p _).map ((Subgroup.subtype _).comp E.toMonoidHom)
  have hvx : t.leftGram (v * x) = I a * t.leftGram v := by
    rw [t.leftGram_mul, ← ha, hv.eq, mul_assoc]
    rfl
  refine ⟨v * x, c⁻¹, ?_⟩
  rw [hb, map_mul, map_mul, gramFixedUnits_scalar, ← gramCentralizerUnits_gram e hn, hvx]

end Conjugacy

end Langlands.BaseChange.Unitary.SimilitudeTorus
