import Langlands.Endoscopy.Weighted.DiagonalDeck
import Langlands.GroupScheme.SpecialLinearInnerForm.GaloisDescent

/-! # Galois descent on the two diagonal charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Langlands.Galois.FiniteField Langlands.CentralSimple
open scoped TensorProduct

universe u v
namespace DiagonalChart
variable {K : Type u} [Field K] {ι : Type v} (D : DiagonalChart K ι) (n : ℕ)
    {B : Type*} [CommRing B]

/-- Ring homomorphisms may send the coefficients through a prescribed field embedding. -/
def liftOver (f : K →+* B) (x : B) (y : ι → B)
    (h : ∀ i, y i ^ n = f (D.a i) + f (D.b i) * x ^ n) : D.Coord n →+* B :=
  letI := f.toAlgebra
  (D.lift n x y h).toRingHom

variable (f : K →+* B) (x : B) (y : ι → B)
    (h : ∀ i, y i ^ n = f (D.a i) + f (D.b i) * x ^ n)

theorem liftOver_base (a : K) : D.liftOver n f x y h (algebraMap K _ a) = f a := by
  let _ := f.toAlgebra
  exact (D.lift n x y h).commutes a

theorem liftOver_t : D.liftOver n f x y h (D.t n) = x := by
  let _ := f.toAlgebra
  exact D.lift_t n x y h

theorem liftOver_z (i : ι) : D.liftOver n f x y h (D.z n i) = y i := by
  let _ := f.toAlgebra
  exact D.lift_z n x y h i

theorem ringHom_ext {g g' : D.Coord n →+* B}
    (ha : ∀ a, g (algebraMap K _ a) = g' (algebraMap K _ a))
    (ht : g (D.t n) = g' (D.t n)) (hz : ∀ i, g (D.z n i) = g' (D.z n i)) : g = g' := by
  let _ := (g.comp (algebraMap K _)).toAlgebra
  let l : D.Coord n →ₐ[K] B := { g with commutes' := fun _ => rfl }
  let r : D.Coord n →ₐ[K] B := { g' with commutes' := fun a => (ha a).symm }
  exact congrArg AlgHom.toRingHom (D.hom_ext n (f := l) (g := r) ht hz)

end DiagonalChart

namespace DiagonalPencil
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (side : Bool)

/-- Transport scalars by `τ` and permute the root variables by left multiplication. -/
def transport (τ : Gal(K/k)) : P.Patch side →+* P.Patch side :=
  (P.chart side).liftOver n ((algebraMap K _).comp τ.toRingEquiv.toRingHom)
    ((P.chart side).t n) (fun σ => (P.chart side).z n (τ * σ)) (by
      intro σ
      rw [DiagonalChart.z_pow, DiagonalChart.rhs]
      have ha : (P.chart side).a (τ * σ) = τ ((P.chart side).a σ) := by
        cases side <;> simp [chart, AlgEquiv.mul_apply]
      have hb : (P.chart side).b (τ * σ) = τ ((P.chart side).b σ) := by
        cases side <;> simp [chart, AlgEquiv.mul_apply]
      rw [ha, hb]
      rfl)

@[simp] theorem transport_base (τ : Gal(K/k)) (a : K) :
    P.transport side τ (algebraMap K _ a) = algebraMap K _ (τ a) := by
  rw [transport, DiagonalChart.liftOver_base]
  rfl

@[simp] theorem transport_t (τ : Gal(K/k)) :
    P.transport side τ ((P.chart side).t n) = (P.chart side).t n := by
  rw [transport, DiagonalChart.liftOver_t]

@[simp] theorem transport_z (τ σ : Gal(K/k)) :
    P.transport side τ ((P.chart side).z n σ) = (P.chart side).z n (τ * σ) := by
  rw [transport, DiagonalChart.liftOver_z]

/-- The descent datum for the coordinates of one chart. -/
def descent : SemilinearGaloisAction k K (P.Patch side) where
  act := P.transport side
  act_algebraMap := P.transport_base side
  act_one x := by
    have he : P.transport side 1 = RingHom.id _ := by
      apply (P.chart side).ringHom_ext n <;> simp
    exact DFunLike.congr_fun he x
  act_mul σ τ x := by
    have he : P.transport side (σ * τ) = (P.transport side σ).comp (P.transport side τ) := by
      apply (P.chart side).ringHom_ext n <;> simp [mul_assoc, AlgEquiv.mul_apply]
    exact DFunLike.congr_fun he x

/-- Coordinate ring over the original field. -/
abbrev rationalPatch := (P.descent side).fixed

/-- Extending scalars recovers the split chart. -/
def splitEquiv : K ⊗[k] P.rationalPatch side ≃ₐ[K] P.Patch side :=
  (P.descent side).descentEquiv

theorem splitEquiv_tmul (a : K) (x : P.rationalPatch side) :
    P.splitEquiv side (a ⊗ₜ[k] x) = algebraMap K _ a * x.val :=
  (P.descent side).descentEquiv_tmul a x

theorem transport_deck (τ : Gal(K/k)) (ξ : rootsOfUnity n K) (x : P.Patch side) :
    P.transport side τ (P.deck side ξ x) = P.deck side ξ (P.transport side τ x) := by
  have he : (P.transport side τ).comp (P.scale side ξ).toRingHom =
      (P.scale side ξ).toRingHom.comp (P.transport side τ) := by
    apply (P.chart side).ringHom_ext n <;> simp [AlgEquiv.mul_apply]
  exact DFunLike.congr_fun he x

/-- The cyclic action preserves the descended algebra. -/
def rationalDeck : rootsOfUnity n K →* (P.rationalPatch side ≃ₐ[k] P.rationalPatch side) where
  toFun ξ := (P.deck side ξ).restrictScalars k |>.subalgebraMap (P.rationalPatch side) |>.trans
    (Subalgebra.equivOfEq _ _ (by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩ τ
        exact (P.transport_deck side τ ξ y).trans (congrArg _ (hy τ))
      · intro hx
        refine ⟨P.deck side ξ⁻¹ x, fun τ => ?_, ?_⟩
        · exact (P.transport_deck side τ ξ⁻¹ x).trans (congrArg _ (hx τ))
        · change P.deck side ξ (P.deck side ξ⁻¹ x) = x
          rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]))
  map_one' := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change P.deck side 1 x.val = x.val
    rw [map_one, AlgEquiv.one_apply]
  map_mul' ξ η := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change P.deck side (ξ * η) x.val = P.deck side ξ (P.deck side η x.val)
    rw [map_mul, AlgEquiv.mul_apply]

@[simp] theorem rationalDeck_apply (ξ : rootsOfUnity n K) (x : P.rationalPatch side) :
    (P.rationalDeck side ξ x).val = P.deck side ξ x.val := rfl

end DiagonalPencil
end Langlands.Endoscopy.Weighted
