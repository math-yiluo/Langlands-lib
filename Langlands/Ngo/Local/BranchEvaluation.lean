import Langlands.GroupScheme.FixedWeil

/-! # Evaluation on a branch of a fixed Weil restriction -/

set_option autoImplicit false
noncomputable section

universe u v

open scoped TensorProduct
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

variable {R B K X : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [CommRing K] [Algebra R K] [AddCommGroup X] {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X)) (H : Subgroup W)
  (p : B →ₐ[R] K) (hp : ∀ w ∈ H, ∀ b, p (ρ w b) = p b)
  (A : Type u) [CommRing A]

/-- Points of the fixed subgroup of a split torus, including all its components. -/
def fixedTorusPoints : Subgroup (Multiplicative X →* Aˣ) where
  carrier := {χ | ∀ w ∈ H, ∀ x : X, χ (.ofAdd (τ w x)) = χ (.ofAdd x)}
  one_mem' _ _ _ := rfl
  mul_mem' := by
    intro a b ha hb w hw x
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, ha w hw x, hb w hw x]
  inv_mem' := by
    intro a ha w hw x
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, ha w hw x]

variable [Algebra R A] [Algebra K A] [IsScalarTower R K A]

/-- Evaluation of the first tensor factor at `p` and extension of coefficients to `A`. -/
def branchPoint : B ⊗[R] A →ₐ[R] A :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom R K A).comp p) (AlgHom.id R A)
    (fun _ _ => Commute.all _ _)

@[simp] theorem branchPoint_tmul (b : B) (a : A) :
    branchPoint p A (b ⊗ₜ[R] a) = algebraMap K A (p b) * a := rfl

include hp in
theorem branchPoint_act (w : W) (hw : w ∈ H) (z : B ⊗[R] A) :
    branchPoint p A (FixedWeil.act ρ (CommAlgCat.of (CommRingCat.of R) A) w z) =
      branchPoint p A z := by
  change branchPoint p A (Algebra.TensorProduct.map (ρ w) (AlgHom.id R A) z) = _
  induction z using TensorProduct.inductionOn with
  | tmul b a => simp [hp w hw b]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- On a test algebra over the residue field, evaluation at an `H`-fixed point
of the cover gives a homomorphism from the fixed Weil group to `T^H`. -/
def neronEvaluation (hp : ∀ w ∈ H, ∀ b, p (ρ w b) = p b) (A : Type u)
    [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A] :
    FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) A) →* fixedTorusPoints τ H A :=
  ((MonoidHom.compHom (Units.map (branchPoint p A).toMonoidHom)).comp
    (FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) A)).subtype).codRestrict _ (by
      intro χ w hw x
      apply Units.ext
      change branchPoint p A (χ.val (.ofAdd (τ w x)) : B ⊗[R] A) =
        branchPoint p A (χ.val (.ofAdd x) : B ⊗[R] A)
      rw [χ.property w x]
      exact branchPoint_act ρ H p hp A w hw _)

@[simp] theorem neronEvaluation_apply
    (χ : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) A)) (x : Multiplicative X) :
    ((neronEvaluation ρ τ H p hp A χ).val x : A) = branchPoint p A (χ.val x) := rfl

variable {A} {A' : Type u} [CommRing A'] [Algebra R A'] [Algebra K A'] [IsScalarTower R K A']

theorem branchPoint_naturality (f : A →ₐ[K] A') (z : B ⊗[R] A) :
    branchPoint p A' (Algebra.TensorProduct.map (AlgHom.id R B) (f.restrictScalars R) z) =
      f (branchPoint p A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Evaluation commutes with extension of the test algebra over `K`. -/
theorem neronEvaluation_naturality (f : A →ₐ[K] A')
    (χ : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) A)) (x : Multiplicative X) :
    (neronEvaluation ρ τ H p hp A'
      (FixedWeil.map ρ τ (CommAlgCat.ofHom (f.restrictScalars R)) χ)).val x =
        Units.map f.toMonoidHom ((neronEvaluation ρ τ H p hp A χ).val x) := by
  apply Units.ext
  exact branchPoint_naturality p f (χ.val x)

end Langlands.Ngo.Local
