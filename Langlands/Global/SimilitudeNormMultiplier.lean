import Langlands.Algebra.CentralSimple.UnitaryReducedNormInvolution
import Langlands.Shimura.Unitary.Signature

/-! # Reduced norm and multiplier on unitary similitude points -/

noncomputable section

open scoped TensorProduct

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.ReducedNorm Langlands.Shimura

section Target

variable (F E : Type*) [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
variable (R : Type*) [CommRing R] [Algebra F R]

/-- Quadratic conjugation on the coefficient units of the center. -/
def conjugateCoefficientUnit : (E ⊗[F] R)ˣ →* (E ⊗[F] R)ˣ :=
  Units.map (Algebra.TensorProduct.map (conjugation F E).toAlgHom (AlgHom.id F R)).toMonoidHom

/-- The unit-valued scalar inclusion `c ↦ 1 ⊗ c` into the extended center. -/
def scalarCoefficientUnit : Rˣ →* (E ⊗[F] R)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : R →ₐ[F] E ⊗[F] R).toMonoidHom

/-- The unit pairs satisfying `x · conjugation(x) = (1 ⊗ c)^n`. -/
def normMultiplierTarget (n : ℕ) : Subgroup ((E ⊗[F] R)ˣ × Rˣ) :=
  let fst := MonoidHom.fst (E ⊗[F] R)ˣ Rˣ
  let snd := MonoidHom.snd (E ⊗[F] R)ˣ Rˣ
  (fst * (conjugateCoefficientUnit F E R).comp fst).eqLocus
    ((powMonoidHom n).comp ((scalarCoefficientUnit F E R).comp snd))

theorem mem_normMultiplierTarget (n : ℕ) (p : (E ⊗[F] R)ˣ × Rˣ) :
    p ∈ normMultiplierTarget F E R n ↔
      p.1 * conjugateCoefficientUnit F E R p.1 = scalarCoefficientUnit F E R p.2 ^ n :=
  Iff.rfl

end Target

section Involution

variable {F B : Type*} [CommRing F] [Ring B] [Algebra F B]

/-- View an algebra involution in the involution structure used by `specialUnitaryPoints`. -/
def asFirstKind (σ : AlgebraInvolution F B) : FirstKindInvolution F B :=
  ⟨σ.linear, σ.map_one, σ.map_mul, σ.involutive⟩

private theorem baseChange_asFirstKind (σ : AlgebraInvolution F B)
    (R : Type*) [CommRing R] [Algebra F R] (x : R ⊗[F] B) :
    (asFirstKind σ).baseChange R x = σ.baseChange R x := rfl

end Involution

section Similitudes

universe u

variable {F E B : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

/-- The relative reduced norm sends the extended involution to coefficient conjugation. -/
theorem relativeNorm_involution (σ : AlgebraInvolution F B)
    (hσ : ∀ a : E, σ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (R : Type u) [CommRing R] [Algebra F R] (x : (R ⊗[F] B)ˣ) :
    relativeNorm F E B R ((σ.baseChange R).units x) =
      conjugateCoefficientUnit F E R (relativeNorm F E B R x) := by
  apply Units.ext
  rw [relativeNorm_val, AlgebraInvolution.units_val, ← baseChange_asFirstKind]
  exact relativeReducedNorm_involution (asFirstKind σ) hσ R x

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem relativeNorm_scalar (R : Type u) [CommRing R] [Algebra F R] (c : Rˣ) :
    relativeNorm F E B R (AlgebraInvolution.scalarUnits (A := R ⊗[F] B) c) =
      scalarCoefficientUnit F E R c ^ reducedDegree E B := by
  apply Units.ext
  rw [relativeNorm_val]
  change reducedNorm E B (E ⊗[F] R) (tensorEquiv F E B R ((c : R) ⊗ₜ[F] (1 : B))) =
    (((1 : E) ⊗ₜ[F] (c : R)) : E ⊗[F] R) ^ reducedDegree E B
  rw [tensorEquiv_tmul, reducedNorm_scalar]

/-- Send an `R`-valued similitude to its relative reduced norm and multiplier. -/
def normMultiplierMap (σ : AlgebraInvolution F B)
    (hσ : ∀ a : E, σ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (R : Type u) [CommRing R] [Algebra F R] :
    (σ.baseChange R).similitudes →* normMultiplierTarget F E R (reducedDegree E B) :=
  (((relativeNorm F E B R).comp (σ.baseChange R).underlyingUnit).prod
    (σ.baseChange R).multiplier).codRestrict _ (fun g => by
      rw [mem_normMultiplierTarget]
      change relativeNorm F E B R g.1.1 * conjugateCoefficientUnit F E R
          (relativeNorm F E B R g.1.1) = scalarCoefficientUnit F E R g.1.2 ^ _
      rw [← relativeNorm_involution σ hσ, ← map_mul,
        ((σ.baseChange R).mem_similitudes_iff_units g.1).mp g.2, relativeNorm_scalar])

@[simp] theorem normMultiplierMap_val (σ : AlgebraInvolution F B)
    (hσ : ∀ a : E, σ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (R : Type u) [CommRing R] [Algebra F R] (g : (σ.baseChange R).similitudes) :
    (normMultiplierMap σ hσ R g).1 = (relativeNorm F E B R g.1.1, g.1.2) := rfl

theorem mem_normMultiplierMap_ker_iff (σ : AlgebraInvolution F B)
    (hσ : ∀ a : E, σ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (R : Type u) [CommRing R] [Algebra F R] (g : (σ.baseChange R).similitudes) :
    g ∈ (normMultiplierMap σ hσ R).ker ↔ relativeNorm F E B R g.1.1 = 1 ∧ g.1.2 = 1 := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, normMultiplierMap_val]
  change (_, _) = (1, 1) ↔ _
  simp only [Prod.mk.injEq]

/-- The kernel of the norm and multiplier map is the special unitary group on `R`-points. -/
def specialUnitaryEquivNormMultiplierKernel (σ : AlgebraInvolution F B)
    (hσ : ∀ a : E, σ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (R : Type u) [CommRing R] [Algebra F R] :
    specialUnitaryPoints E (asFirstKind σ) R ≃* (normMultiplierMap σ hσ R).ker where
  toFun g := by
    have hg := (mem_specialUnitaryPoints (asFirstKind σ) g.1).mp g.2
    let a : (σ.baseChange R).similitudes := ⟨(g.1, 1), by
      rw [AlgebraInvolution.mem_similitudes_iff, ← baseChange_asFirstKind]
      change (g.1 : R ⊗[F] B) * (asFirstKind σ).baseChange R g.1 =
        algebraMap R (R ⊗[F] B) 1
      rw [map_one]
      exact hg.1⟩
    exact ⟨a, (mem_normMultiplierMap_ker_iff σ hσ R a).mpr ⟨hg.2, rfl⟩⟩
  invFun g := by
    have hg := (mem_normMultiplierMap_ker_iff σ hσ R g.1).mp g.2
    refine ⟨g.1.1.1, (mem_specialUnitaryPoints (asFirstKind σ) _).mpr ⟨?_, hg.1⟩⟩
    rw [baseChange_asFirstKind, ((σ.baseChange R).mem_similitudes_iff g.1.1).mp g.1.2, hg.2]
    exact map_one (algebraMap R (R ⊗[F] B))
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl ((mem_normMultiplierMap_ker_iff σ hσ R g.1).mp g.2).2.symm
  map_mul' _ _ := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (one_mul 1).symm

omit [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B] [IsScalarTower F E B] in
/-- Hermitian twisting leaves the action of the involution on the center unchanged. -/
theorem adjoint_apply_center (σ : AlgebraInvolution F B)
    (h : Bˣ) (hh : σ (h : B) = h)
    (hσ : ∀ a : E, σ (algebraMap E B a) = algebraMap E B (conjugation F E a)) (a : E) :
    σ.adjoint h hh (algebraMap E B a) = algebraMap E B (conjugation F E a) := by
  rw [AlgebraInvolution.adjoint_apply, hσ, mul_assoc,
    Algebra.commutes (conjugation F E a) (h : B), ← mul_assoc, Units.inv_mul, one_mul]

end Similitudes

end Langlands.CentralSimple.UnitaryPoints
