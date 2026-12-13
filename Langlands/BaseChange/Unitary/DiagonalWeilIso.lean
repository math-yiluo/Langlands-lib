import Langlands.BaseChange.Unitary.DiagonalParameterUnits
import Langlands.GroupScheme.Torus.WeilRestriction
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Diagonal similitudes as a Weil restriction of the multiplicative group -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.BaseChange.Unitary.DiagonalParameter

open AdjointPattern PartnerProjection Shimura GroupScheme

variable {W : Type u} [Fintype W] [DecidableEq W]
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]

/-- Coefficient algebra of independent parameters. -/
abbrev Coeff (R : Type u) (E : W → Type u) (n : ℕ) :=
  (First n → ∀ w, E w) × (Extra n → R)

variable (R E) (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]

open Algebra.TensorProduct in
/-- Distribute the tensor product over the finite products of coefficient rings. -/
def distribute : Coeff R E n ⊗[R] A ≃ₐ[R]
    (First n → ∀ w, A ⊗[R] E w) × (Extra n → A) :=
  (Algebra.TensorProduct.comm R _ _).trans <| (prodRight R R A _ _).trans <| AlgEquiv.prodCongr
    ((piRight R R A (fun _ : First n => ∀ w, E w)).trans <|
      AlgEquiv.piCongrRight (fun _ => piRight R R A E))
    (piScalarRight R R A (Extra n))

def distributeUnits : (Coeff R E n ⊗[R] A)ˣ ≃*
    (First n → (∀ w, A ⊗[R] E w)ˣ) × (Extra n → Aˣ) :=
  (Units.mapEquiv (distribute R E n A).toMulEquiv).trans <|
    MulEquiv.prodUnits.trans (MulEquiv.prodCongr MulEquiv.piUnits MulEquiv.piUnits)

variable {R E A} {B : Type u} [CommRing B] [Algebra R B]

private theorem distribute_entry (f : A →ₐ[R] B) (x : Coeff R E n ⊗[R] A)
    (j : First n) (w : W) :
    (distribute R E n B (Algebra.TensorProduct.lTensor (S := Coeff R E n) _ f x)).1 j w =
      AlgebraInvolution.changeCoefficients f ((distribute R E n A x).1 j w) := by
  induction x using TensorProduct.inductionOn with
  | tmul p a => rfl
  | add x y hx hy => simp only [map_add, Prod.fst_add, Pi.add_apply, hx, hy]

private theorem distribute_scalar (f : A →ₐ[R] B) (x : Coeff R E n ⊗[R] A)
    (j : Extra n) :
    (distribute R E n B (Algebra.TensorProduct.lTensor (S := Coeff R E n) _ f x)).2 j =
      f ((distribute R E n A x).2 j) := by
  induction x using TensorProduct.inductionOn with
  | tmul p a => exact (map_smul f (p.2 j) a).symm
  | add x y hx hy => simp only [map_add, Prod.snd_add, Pi.add_apply, hx, hy]

variable {bar : W → W} {c : ∀ w, E (bar w) →ₐ[R] E w}
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  (hn : ScalarNorm c) {κ : W → Type u} [∀ w, Fintype (κ w)]
  (b : ∀ w, Module.Basis (κ w) R (E w))
  (ht : ScalarTrace c) (i : W) [Nontrivial (E i)]
  [∀ w, Module.Finite R (E w)] [∀ w, Module.Free R (E w)]

local notation "R₀" => CommRingCat.of R
local notation "𝒜" T => (Opposite.unop (Functor.obj (algΓ R₀) T) : CommAlgCat R₀)

private def restrict {T T' : Over (Spec R₀)} (a : T' ⟶ T) :
    ((First n → (∀ w, (𝒜 T) ⊗[R] E w)ˣ) × (Extra n → (𝒜 T)ˣ)) →*
    ((First n → (∀ w, (𝒜 T') ⊗[R] E w)ˣ) × (Extra n → (𝒜 T')ˣ)) :=
  let f := ((algΓ R₀).map a).unop.hom
  let g : (∀ w, (𝒜 T) ⊗[R] E w) →* (∀ w, (𝒜 T') ⊗[R] E w) :=
    { toFun := fun x w => AlgebraInvolution.changeCoefficients f (x w)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  { toFun := fun x => (fun j => Units.map g (x.1 j), fun j => Units.map f.toMonoidHom (x.2 j))
    map_one' := Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)
    map_mul' := fun _ _ => Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _) }

set_option maxHeartbeats 800000 in
/-- The diagonal group is the multiplicative group of the independent coefficient algebra. -/
def weilIso : (diagonal bar n).group c hc b ≅ WeilGm.groupScheme R₀ (Coeff R E n) :=
  isoOfPointModels (fun T : Over (Spec R₀) =>
      (First n → (∀ w, (𝒜 T) ⊗[R] E w)ˣ) × (Extra n → (𝒜 T)ˣ))
    (restrict (E := E) n) (testEquiv hc hn b ht i n)
    (fun T => (WeilGm.pointsEquiv R₀ (Coeff R E n) T).trans (distributeUnits R E n (𝒜 T)))
    (by
      intro T T' a x
      exact Prod.ext (funext fun j => Units.ext (funext fun w => testEquiv_entry hc hn b ht i a x j w))
        (funext fun j => Units.ext (testEquiv_scalar hc hn b ht i a x j)))
    (by
      intro T T' a x
      rw [MulEquiv.trans_apply, WeilGm.pointsEquiv_naturality]
      let f := ((algΓ R₀).map a).unop.hom
      let y := (WeilGm.pointsEquiv R₀ (Coeff R E n) T x).val
      exact Prod.ext (funext fun j => Units.ext (funext fun w => distribute_entry n f y j w))
        (funext fun j => Units.ext (distribute_scalar n f y j)))

end Langlands.BaseChange.Unitary.DiagonalParameter
