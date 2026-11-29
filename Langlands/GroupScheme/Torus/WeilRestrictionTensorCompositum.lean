import Langlands.GroupScheme.Torus.WeilRestrictionNormBaseChange
import Langlands.GroupScheme.Torus.WeilRestrictionEvaluation
import Mathlib.FieldTheory.LinearDisjoint

/-! # Weil tensor units after a change to a compositum -/

noncomputable section

universe u

open scoped TensorProduct

namespace Langlands.GroupScheme.WeilGm

open Langlands.Algebra

section Compositum

variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
  (K B : IntermediateField F Ω) [FiniteDimensional F K]

local notation "C" => IntermediateField.extendScalars (F := K) (E := K ⊔ B) le_sup_left

/-- For intermediate fields of coprime degrees, multiplication identifies the
tensor algebra over the first field with the compositum. -/
def coprimeCompositumAlgEquiv
    (h : (Module.finrank F K).Coprime (Module.finrank F B)) :
    K ⊗[F] B ≃ₐ[K] C := by
  let ld := (IntermediateField.linearDisjoint_iff' (A := K) (B := B)).mp
    (IntermediateField.LinearDisjoint.of_finrank_coprime h)
  let e : K ⊗[F] B ≃ₐ[F] (K ⊔ B : IntermediateField F Ω) :=
    ld.mulMap.trans (Subalgebra.equivOfEq _ _
      (IntermediateField.sup_toSubalgebra_of_left K B).symm)
  refine AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun x => Subtype.ext ?_)
  change (ld.mulMap (x ⊗ₜ[F] (1 : B))).val = (x : Ω)
  rw [Subalgebra.LinearDisjoint.val_mulMap_tmul, OneMemClass.coe_one, mul_one]

@[simp] theorem coprimeCompositumAlgEquiv_tmul_val
    (h : (Module.finrank F K).Coprime (Module.finrank F B)) (x : K) (y : B) :
    (coprimeCompositumAlgEquiv K B h (x ⊗ₜ[F] y) : Ω) = (x : Ω) * (y : Ω) :=
  rfl

end Compositum

section Tensor

variable {F K B P R : Type u} [CommRing F] [CommRing K] [CommRing B] [CommRing P]
  [CommRing R] [Algebra F K] [Algebra F B] [Algebra K P] [Algebra K R] [Algebra F R]
  [IsScalarTower F K R] (e : K ⊗[F] B ≃ₐ[K] P)

/-- Rewrite the Weil coefficient tensor after scalar extension and an algebra
identification of the extended first factor. -/
def identifiedBaseChangeTensorEquiv : B ⊗[F] R ≃+* P ⊗[K] R :=
  (baseChangeTensorEquiv F K B R).trans
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : R ≃ₐ[K] R)).toRingEquiv

@[simp] theorem identifiedBaseChangeTensorEquiv_tmul (b : B) (r : R) :
    identifiedBaseChangeTensorEquiv e (b ⊗ₜ[F] r) = (e ((1 : K) ⊗ₜ[F] b)) ⊗ₜ[K] r := by
  simp [identifiedBaseChangeTensorEquiv]

/-- The tensor comparison is natural when the coefficient map respects the new base. -/
theorem identifiedBaseChangeTensorEquiv_natural
    {R' : Type u} [CommRing R'] [Algebra K R'] [Algebra F R'] [IsScalarTower F K R']
    (f : R →ₐ[K] R') (x : B ⊗[F] R) :
    identifiedBaseChangeTensorEquiv e (Algebra.TensorProduct.lTensor (S := B) B
        (f.restrictScalars F) x) =
      Algebra.TensorProduct.lTensor (S := P) P f (identifiedBaseChangeTensorEquiv e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The tensor comparison preserves `Langlands.Algebra.tensorNorm`, which is
`Algebra.norm R` after swapping the tensor factors. When the tensor algebra has a
finite `R`-basis this is the determinant of multiplication; `Algebra.norm R` is
constantly `1` when no finite `R`-basis exists, and the equality then compares
these conventional values. -/
theorem tensorNorm_identifiedBaseChange (x : B ⊗[F] R) :
    tensorNorm K P R (identifiedBaseChangeTensorEquiv e x) = tensorNorm F B R x := by
  rw [← tensorNorm_baseChange F K B R x]
  change tensorNorm K P R (Algebra.TensorProduct.congr e (AlgEquiv.refl : R ≃ₐ[K] R)
    (baseChangeTensorEquiv F K B R x)) = tensorNorm K (K ⊗[F] B) R (baseChangeTensorEquiv F K B R x)
  generalize baseChangeTensorEquiv F K B R x = y
  let s := Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e
  have h (z : (K ⊗[F] B) ⊗[K] R) :
      Algebra.TensorProduct.comm K P R (Algebra.TensorProduct.congr e (AlgEquiv.refl : R ≃ₐ[K] R) z) =
        s (Algebra.TensorProduct.comm K (K ⊗[F] B) R z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b r => simp [s]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  change Algebra.norm R
      (Algebra.TensorProduct.comm K P R
        (Algebra.TensorProduct.congr e (AlgEquiv.refl : R ≃ₐ[K] R) y)) =
    Algebra.norm R (Algebra.TensorProduct.comm K (K ⊗[F] B) R y)
  rw [h, Algebra.norm_eq_of_algEquiv]

/-- The comparison on units preserves `Langlands.Algebra.tensorNormUnits`, the
restriction of `tensorNorm` to units, with the same convention for `Algebra.norm R`. -/
theorem tensorNormUnits_identifiedBaseChange (x : (B ⊗[F] R)ˣ) :
    tensorNormUnits K P R (Units.map (identifiedBaseChangeTensorEquiv e).toMonoidHom x) =
      tensorNormUnits F B R x := by
  apply Units.ext
  exact tensorNorm_identifiedBaseChange e x.val

/-- The diagonal tensor evaluations agree when the two coefficient inclusions agree. -/
theorem evaluationCoefficient_identifiedBaseChange
    [Algebra B R] [IsScalarTower F B R] [Algebra P R] [IsScalarTower K P R]
    (h : ∀ b : B, algebraMap P R (e ((1 : K) ⊗ₜ[F] b)) = algebraMap B R b)
    (x : B ⊗[F] R) :
    evaluationCoefficient K P R (identifiedBaseChangeTensorEquiv e x) =
      evaluationCoefficient F B R x := by
  induction x using TensorProduct.inductionOn with
  | tmul b r => simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

end Langlands.GroupScheme.WeilGm
