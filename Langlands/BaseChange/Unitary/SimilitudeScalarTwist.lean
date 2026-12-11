import Langlands.BaseChange.Unitary.FrobeniusCompletionTwist
import Langlands.BaseChange.Unitary.LangHermitianTwist

/-! # Frobenius on the split form of a unitary similitude group -/

noncomputable section

set_option autoImplicit false

open Matrix
open Langlands.GroupTheory (LangSurjective)
open Langlands.UnitaryDiscriminant
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section Generic

variable {n : ℕ} {R : Type*} [CommRing R]

/-- On `GL_n(R) × Rˣ`, apply `τ` to the matrix and `ρ` to the unit, and multiply the
new matrix by the new unit as a scalar. -/
def scalarTwistAut (τ : MulAut (GL (Fin n) R)) (ρ : MulAut Rˣ) :
    MulAut (GL (Fin n) R × Rˣ) where
  toFun x := (GeneralLinearGroup.scalar (Fin n) (ρ x.2) * τ x.1, ρ x.2)
  invFun x := (τ.symm (GeneralLinearGroup.scalar (Fin n) x.2⁻¹ * x.1), ρ.symm x.2)
  left_inv x := by
    refine Prod.ext ?_ (ρ.symm_apply_apply x.2)
    change τ.symm (GeneralLinearGroup.scalar (Fin n) (ρ x.2)⁻¹ *
      (GeneralLinearGroup.scalar (Fin n) (ρ x.2) * τ x.1)) = x.1
    rw [map_inv, inv_mul_cancel_left, MulEquiv.symm_apply_apply]
  right_inv x := by
    refine Prod.ext ?_ (ρ.apply_symm_apply x.2)
    change GeneralLinearGroup.scalar (Fin n) (ρ (ρ.symm x.2)) *
      τ (τ.symm (GeneralLinearGroup.scalar (Fin n) x.2⁻¹ * x.1)) = x.1
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_inv, mul_inv_cancel_left]
  map_mul' x y := by
    refine Prod.ext ?_ (map_mul ρ x.2 y.2)
    change GeneralLinearGroup.scalar (Fin n) (ρ (x.2 * y.2)) * τ (x.1 * y.1) =
      GeneralLinearGroup.scalar (Fin n) (ρ x.2) * τ x.1 *
        (GeneralLinearGroup.scalar (Fin n) (ρ y.2) * τ y.1)
    rw [map_mul, map_mul, map_mul]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, GeneralLinearGroup.scalar_commute, mul_assoc]

theorem scalarTwistAut_apply (τ : MulAut (GL (Fin n) R)) (ρ : MulAut Rˣ)
    (x : GL (Fin n) R × Rˣ) :
    scalarTwistAut τ ρ x = (GeneralLinearGroup.scalar (Fin n) (ρ x.2) * τ x.1, ρ x.2) := rfl

/-- If `τ` maps scalars to scalars, the powers of the twist keep its shape, with some
scalar factor depending on the unit. -/
theorem scalarTwistAut_pow_apply (τ : MulAut (GL (Fin n) R)) (ρ : MulAut Rˣ)
    (hτ : ∀ u : Rˣ, ∃ v : Rˣ,
      τ (GeneralLinearGroup.scalar (Fin n) u) = GeneralLinearGroup.scalar (Fin n) v)
    (m : ℕ) :
    ∃ s : Rˣ → Rˣ, ∀ x : GL (Fin n) R × Rˣ,
      (scalarTwistAut τ ρ ^ m) x =
        (GeneralLinearGroup.scalar (Fin n) (s x.2) * (τ ^ m) x.1, (ρ ^ m) x.2) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun x => ?_⟩
    simp only [pow_zero, MulAut.one_apply, map_one, one_mul]
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    choose v hv using hτ
    refine ⟨fun a => ρ ((ρ ^ m) a) * v (s a), fun x => ?_⟩
    rw [pow_succ', MulAut.mul_apply, hs, scalarTwistAut_apply, pow_succ', pow_succ',
      MulAut.mul_apply, MulAut.mul_apply]
    refine Prod.ext ?_ rfl
    change GeneralLinearGroup.scalar (Fin n) (ρ ((ρ ^ m) x.2)) *
      τ (GeneralLinearGroup.scalar (Fin n) (s x.2) * (τ ^ m) x.1) = _
    rw [map_mul, hv, ← mul_assoc, ← map_mul]

/-- Lang's equation for a power of the twist reduces to Lang's equations for the same
powers of `τ` and `ρ`. -/
theorem langSurjective_scalarTwistAut_pow (τ : MulAut (GL (Fin n) R)) (ρ : MulAut Rˣ)
    (hτ : ∀ u : Rˣ, ∃ v : Rˣ,
      τ (GeneralLinearGroup.scalar (Fin n) u) = GeneralLinearGroup.scalar (Fin n) v)
    (m : ℕ) (h₁ : LangSurjective (τ ^ m : MulAut (GL (Fin n) R)))
    (h₂ : LangSurjective (ρ ^ m : MulAut Rˣ)) :
    LangSurjective (scalarTwistAut τ ρ ^ m : MulAut (GL (Fin n) R × Rˣ)) := by
  obtain ⟨s, hs⟩ := scalarTwistAut_pow_apply τ ρ hτ m
  rintro ⟨y, b⟩
  obtain ⟨c, hc⟩ := h₂ b
  obtain ⟨x, hx⟩ := h₁ (GeneralLinearGroup.scalar (Fin n) (s c)⁻¹ * y)
  refine ⟨(x, c), ?_⟩
  rw [hs]
  refine Prod.ext ?_ hc
  change x⁻¹ * (GeneralLinearGroup.scalar (Fin n) (s c) * (τ ^ m) x) = y
  rw [← mul_assoc, ← GeneralLinearGroup.scalar_commute, mul_assoc, hx, map_inv,
    mul_inv_cancel_left]

theorem generalLinearCoeffAut_scalar (φ : R ≃+* R) (u : Rˣ) :
    generalLinearCoeffAut φ (GeneralLinearGroup.scalar (Fin n) u) =
      GeneralLinearGroup.scalar (Fin n) (Units.mapEquiv φ.toMulEquiv u) := by
  apply Units.ext
  ext i j
  change φ (Matrix.scalar (Fin n) (u : R) i j) = Matrix.scalar (Fin n) (φ u) i j
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem invTranspose_scalar (u : Rˣ) :
    invTranspose (GeneralLinearGroup.scalar (Fin n) u) = GeneralLinearGroup.scalar (Fin n) u⁻¹ := by
  apply Units.ext
  rw [coe_invTranspose, ← map_inv, GeneralLinearGroup.coe_scalar]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.scalar_apply, Matrix.diagonal_apply, eq_comm]

/-- The Hermitian twist `g ↦ J (φ g)⁻ᵀ J⁻¹` sends the scalar `u` to the scalar `φ(u)⁻¹`. -/
theorem conjInverseTransposeCoeff_scalar (φ : R ≃+* R) (J : GL (Fin n) R) (u : Rˣ) :
    (MulAut.conj J * inverseTransposeAut * generalLinearCoeffAut φ : MulAut (GL (Fin n) R))
        (GeneralLinearGroup.scalar (Fin n) u) =
      GeneralLinearGroup.scalar (Fin n) (Units.mapEquiv φ.toMulEquiv u)⁻¹ := by
  rw [MulAut.mul_apply, MulAut.mul_apply, generalLinearCoeffAut_scalar]
  change J * invTranspose (GeneralLinearGroup.scalar (Fin n) _) * J⁻¹ = _
  rw [invTranspose_scalar, ← GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]

/-- The Hermitian similitude twist: `(g, a) ↦ (φ(a) J (φ g)⁻ᵀ J⁻¹, φ(a))`. -/
def hermitianSimilitudeAut (φ : R ≃+* R) (J : GL (Fin n) R) : MulAut (GL (Fin n) R × Rˣ) :=
  scalarTwistAut (MulAut.conj J * inverseTransposeAut * generalLinearCoeffAut φ)
    (Units.mapEquiv φ.toMulEquiv)

theorem units_mapEquiv_pow_apply_coe (φ : R ≃+* R) (m : ℕ) (u : Rˣ) :
    (((Units.mapEquiv φ.toMulEquiv ^ m : MulAut Rˣ) u : Rˣ) : R) = (φ ^ m) (u : R) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply, pow_succ']
    change φ _ = φ ((φ ^ m) (u : R))
    rw [ih]

/-- The square of the Hermitian similitude twist is `φ²` on both factors, when
`(φ J)ᵀ = J`. -/
theorem hermitianSimilitudeAut_sq (φ : R ≃+* R) (J : GL (Fin n) R)
    (hJ : (generalLinearCoeffAut φ J).val.transpose = J.val) (x : GL (Fin n) R × Rˣ) :
    (hermitianSimilitudeAut φ J ^ 2) x =
      ((generalLinearCoeffAut φ ^ 2 : MulAut (GL (Fin n) R)) x.1,
        (Units.mapEquiv φ.toMulEquiv ^ 2 : MulAut Rˣ) x.2) := by
  set τ := MulAut.conj J * inverseTransposeAut * generalLinearCoeffAut (I := Fin n) φ
  set ρ : MulAut Rˣ := Units.mapEquiv φ.toMulEquiv
  have hsq := conjInverseTransposeFrobenius_sq φ J hJ
  rw [pow_two, MulAut.mul_apply]
  refine Prod.ext ?_ (by rw [pow_two]; rfl)
  change GeneralLinearGroup.scalar (Fin n) (ρ (ρ x.2)) *
    τ (GeneralLinearGroup.scalar (Fin n) (ρ x.2) * τ x.1) = _
  rw [map_mul, conjInverseTransposeCoeff_scalar, ← mul_assoc, ← map_mul, mul_inv_cancel,
    map_one, one_mul, ← MulAut.mul_apply, ← pow_two, hsq]

/-- Lang's equation for positive powers of the Hermitian similitude twist, from Lang's
equations for the Hermitian twist and for `φ` on `GL_1`. -/
theorem langSurjective_hermitianSimilitudeAut_pow (φ : R ≃+* R) (J : GL (Fin n) R) (m : ℕ)
    (h₁ : LangSurjective ((MulAut.conj J * inverseTransposeAut * generalLinearCoeffAut φ) ^ m :
      MulAut (GL (Fin n) R)))
    (h₂ : LangSurjective (generalLinearCoeffAut φ ^ m : MulAut (GL (Fin 1) R))) :
    LangSurjective (hermitianSimilitudeAut φ J ^ m : MulAut (GL (Fin n) R × Rˣ)) := by
  refine langSurjective_scalarTwistAut_pow _ _ (fun u => ⟨_, conjInverseTransposeCoeff_scalar φ J u⟩)
    m h₁ ?_
  refine langSurjective_of_intertwining (GeneralLinearGroup.det (n := Fin 1) (R := R)) ?_ ?_ h₂
  · intro u
    refine ⟨GeneralLinearGroup.scalar (Fin 1) u, Units.ext ?_⟩
    simp
  · intro g
    apply Units.ext
    rw [units_mapEquiv_pow_apply_coe, generalLinearCoeffAut_pow]
    change (φ ^ m : R ≃+* R) (g : Matrix (Fin 1) (Fin 1) R).det =
      ((φ ^ m : R ≃+* R).toRingHom.mapMatrix (g : Matrix (Fin 1) (Fin 1) R)).det
    exact RingHom.map_det ((φ ^ m : R ≃+* R) : R →+* R) _

/-- A map of rings compatible with the coefficient automorphisms intertwines the
Hermitian similitude twists. -/
theorem hermitianSimilitudeAut_map {S : Type*} [CommRing S] (f : R →+* S) (φ : R ≃+* R)
    (ψ : S ≃+* S) (hf : ∀ r, ψ (f r) = f (φ r)) (J : GL (Fin n) R)
    (x : GL (Fin n) R × Rˣ) :
    hermitianSimilitudeAut ψ (GeneralLinearGroup.map f J)
        ((GeneralLinearGroup.map f).prodMap (Units.map f.toMonoidHom) x) =
      (GeneralLinearGroup.map f).prodMap (Units.map f.toMonoidHom)
        (hermitianSimilitudeAut φ J x) := by
  have hcoeff (g : GL (Fin n) R) :
      generalLinearCoeffAut ψ (GeneralLinearGroup.map f g) =
        GeneralLinearGroup.map f (generalLinearCoeffAut φ g) := by
    apply Units.ext
    ext i j
    exact hf _
  have hunit (u : Rˣ) :
      Units.mapEquiv ψ.toMulEquiv (Units.map f.toMonoidHom u) =
        Units.map f.toMonoidHom (Units.mapEquiv φ.toMulEquiv u) :=
    Units.ext (hf _)
  have hscalar (u : Rˣ) :
      GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin n) u) =
        GeneralLinearGroup.scalar (Fin n) (Units.map f.toMonoidHom u) := by
    apply Units.ext
    ext i j
    change f (Matrix.scalar (Fin n) (u : R) i j) = Matrix.scalar (Fin n) (f u) i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  refine Prod.ext ?_ (hunit x.2)
  change GeneralLinearGroup.scalar (Fin n) (Units.mapEquiv ψ.toMulEquiv
      (Units.map f.toMonoidHom x.2)) *
    (MulAut.conj (GeneralLinearGroup.map f J) * inverseTransposeAut * generalLinearCoeffAut ψ :
      MulAut (GL (Fin n) S)) (GeneralLinearGroup.map f x.1) =
    GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin n) (Units.mapEquiv φ.toMulEquiv x.2) *
      (MulAut.conj J * inverseTransposeAut * generalLinearCoeffAut φ : MulAut (GL (Fin n) R)) x.1)
  rw [map_mul, hscalar, hunit, MulAut.mul_apply, hcoeff, ← generalLinear_map_conjInverseTranspose]
  rfl

end Generic

section Intertwining

variable {A I : Type*} [Group A] [Group I] (σ : MulAut A) (σI : MulAut I) (i : I →* A)

theorem pow_apply_of_intertwining (h : ∀ x, σ (i x) = i (σI x)) (m : ℕ) (x : I) :
    (σ ^ m) (i x) = i ((σI ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', MulAut.mul_apply, ih, h, ← MulAut.mul_apply, ← pow_succ']

/-- The image of an intertwining homomorphism is stable under the automorphism. -/
theorem mem_range_iff_of_intertwining (h : ∀ x, σ (i x) = i (σI x)) (x : A) :
    σ x ∈ i.range ↔ x ∈ i.range := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨σI.symm y, σ.injective (by rw [h, σI.apply_symm_apply, hy])⟩
  · rintro ⟨y, rfl⟩
    exact ⟨σI y, (h y).symm⟩

/-- Lang's equation on the image of an intertwining homomorphism. -/
theorem langSurjective_restrict_range (h : ∀ x, σ (i x) = i (σI x))
    (hlang : LangSurjective σI) :
    LangSurjective (restrictAut σ i.range (mem_range_iff_of_intertwining σ σI i h)) :=
  langSurjective_of_intertwining i.rangeRestrict i.rangeRestrict_surjective
    (fun x => Subtype.ext (h x)) hlang

end Intertwining

section Completion

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- The split form `GL_n × GL_1` of a unitary similitude group, over the fraction
field of the completed maximal unramified integers. -/
abbrev CompletedSimilitudeAmbient := CompletedGL F n × (FractionRing (Integers F))ˣ

/-- The integral points `GL_n × GL_1` over the completed maximal unramified integers. -/
abbrev IntegralSimilitudeAmbient := GL (Fin n) (Integers F) × (Integers F)ˣ

/-- Frobenius of the unitary similitude group of the Hermitian form `J`, on completed
points in split form. -/
def completedSimilitudeFrobenius (J : GL (Fin n) (Integers F)) :
    MulAut (CompletedSimilitudeAmbient F n) :=
  hermitianSimilitudeAut (fractionArithmeticFrobenius F) (completedGLIntegralMap F n J)

/-- Frobenius of the unitary similitude group of the Hermitian form `J`, on integral
points in split form. -/
def integralSimilitudeFrobenius (J : GL (Fin n) (Integers F)) :
    MulAut (IntegralSimilitudeAmbient F n) :=
  hermitianSimilitudeAut (arithmeticFrobenius F).toRingEquiv J

/-- Integral points as completed points. -/
def similitudeIntegralMap : IntegralSimilitudeAmbient F n →* CompletedSimilitudeAmbient F n :=
  (completedGLIntegralMap F n).prodMap
    (Units.map (algebraMap (Integers F) (FractionRing (Integers F))).toMonoidHom)

theorem completedSimilitudeFrobenius_integralMap (J : GL (Fin n) (Integers F))
    (x : IntegralSimilitudeAmbient F n) :
    completedSimilitudeFrobenius F n J (similitudeIntegralMap F n x) =
      similitudeIntegralMap F n (integralSimilitudeFrobenius F n J x) :=
  hermitianSimilitudeAut_map (algebraMap (Integers F) (FractionRing (Integers F))) _ _
    (fractionArithmeticFrobenius_algebraMap F) J x

theorem completedHermitianForm_transpose (J : GL (Fin n) (Integers F))
    (hJ : (generalLinearArithmeticFrobenius F n J).val.transpose = J.val) :
    (generalLinearCoeffAut (fractionArithmeticFrobenius F)
      (completedGLIntegralMap F n J)).val.transpose = (completedGLIntegralMap F n J).val := by
  change (completedGLFrobenius F n (completedGLIntegralMap F n J)).val.transpose = _
  rw [completedGLFrobenius_integralMap]
  change ((generalLinearArithmeticFrobenius F n J).val.map
    (algebraMap (Integers F) (FractionRing (Integers F))))ᵀ =
      J.val.map (algebraMap (Integers F) (FractionRing (Integers F)))
  rw [← Matrix.transpose_map, hJ]

/-- The square of Frobenius is arithmetic Frobenius squared on both factors. -/
theorem completedSimilitudeFrobenius_sq (J : GL (Fin n) (Integers F))
    (hJ : (generalLinearArithmeticFrobenius F n J).val.transpose = J.val)
    (x : CompletedSimilitudeAmbient F n) :
    (completedSimilitudeFrobenius F n J ^ 2) x =
      ((completedGLFrobenius F n ^ 2 : MulAut (CompletedGL F n)) x.1,
        (Units.mapEquiv (fractionArithmeticFrobenius F).toMulEquiv ^ 2 :
          MulAut (FractionRing (Integers F))ˣ) x.2) :=
  hermitianSimilitudeAut_sq _ _ (completedHermitianForm_transpose F n J hJ) x

/-- Lang's equation for every positive power of integral Frobenius. -/
theorem langSurjective_integralSimilitudeFrobenius_pow (J : GL (Fin n) (Integers F))
    (hJ : (generalLinearArithmeticFrobenius F n J).val.transpose = J.val) (m : ℕ) (hm : 0 < m) :
    LangSurjective (integralSimilitudeFrobenius F n J ^ m :
      MulAut (IntegralSimilitudeAmbient F n)) :=
  langSurjective_hermitianSimilitudeAut_pow _ J m ((langSurjective_hermitianTwist F n J hJ).2 m hm)
    (langSurjective_generalLinear F 1 m hm)

end Completion

end Langlands.BaseChange.Unitary
