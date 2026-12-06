import Langlands.RingTheory.Coalgebra.GroupAlgebraCocycleTwist
import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # The central double twist of a Hopf algebra over a finite group

Let `R` be a commutative ring, `M` an additive commutative group, `H` a commutative Hopf
algebra over `R` with a bialgebra homomorphism `r : H → R[M]`, so that `H` is `M`-graded by the
coaction `(r ⊗ id) ∘ Δ`, and `E` a finite group. Twisting data `D : DoubleTwistDatum R M E`
consist of functions `σ : M → E → E → Rˣ` and `τ : E → M → M → Rˣ` with the conditions
below. On the `R`-module `E → H` the module defines

* the product `(F ⋆ G)(e) = ∑_{a, b} τ_e(a, b) F(e)_a G(e)_b`, fibrewise the twisted product
  of `Langlands.RingTheory.Coalgebra.GroupAlgebraCocycleTwist` (`DoubleTwist r D`, a
  commutative `R`-algebra);
* the comultiplication
  `Δ F = ∑_{e₁, e₂} ∑_m σ_m(e₁, e₂) (ι_{e₁} ⊗ ι_{e₂}) Δ_H(F(e₁ e₂)_m)` (`doubleTwistComul`),
  where `ι_e : H → E → H` puts an element in the fibre over `e`;
* the counit `ε(F) = ε_H(F(1))` (`doubleTwistCounit`);
* the antipode `S(F)(e) = ∑_m κ_m(e) S_H(F(e⁻¹)_m)` with
  `κ_m(e) = (σ_m(e⁻¹, e) τ_e(-m, m))⁻¹` (`doubleTwistAntipode`).

The propositions `IsDoubleTwistCoalgebra`, `IsDoubleTwistBialgebra` and
`IsDoubleTwistAntipode` state the axioms of a coalgebra, of a bialgebra and of the antipode
for these maps; `DoubleTwist.coalgebra`, `DoubleTwist.bialgebra` and `DoubleTwist.hopfAlgebra`
build the corresponding Mathlib structures from them. The statements
`DoubleTwistCoalgebraStatement`, `DoubleTwistBialgebraStatement` and
`DoubleTwistAntipodeStatement` assert that the axioms hold when `r` is central. The module
proves the basic formulas for the fibre inclusions (`ofFibre`), the fibre evaluations
(`evalFibre`), the product, the comultiplication and the counit on homogeneous elements.
-/

noncomputable section

universe u v w x

open TensorProduct

namespace Langlands.RingTheory.GroupAlgebraComodule

variable {R : Type u} [CommRing R] {M : Type v}

section WeightScale

variable {V : Type w} [AddCommGroup V] [Module R V] (ζ : V →ₗ[R] AddMonoidAlgebra R M ⊗[R] V)

/-- The linear map `x ↦ ∑_m c(m) x_m` multiplying the component of weight `m` by `c(m)`. -/
def weightScale (c : M → R) : V →ₗ[R] V :=
  Finsupp.lsum R (fun m => c m • LinearMap.id) ∘ₗ components ζ

theorem weightScale_apply (c : M → R) (x : V) :
    weightScale ζ c x = (components ζ x).sum fun m y => c m • y := by
  simp [weightScale]
  rfl

theorem weightScale_of_mem (c : M → R) {m : M} {x : V} (hx : x ∈ weightSubmodule ζ m) :
    weightScale ζ c x = c m • x := by
  rw [weightScale_apply, components_of_mem _ hx, Finsupp.sum_single_index (by simp)]

end WeightScale

section Datum

variable (R M) (E : Type x) [AddMonoid M] [Group E]

/-- Twisting data for the central double twist over a finite group `E`: a family `σ_m` of
normalized 2-cocycles `E × E → Rˣ` indexed by weights `m : M`, a family `τ_e` of symmetric
normalized 2-cocycles `M × M → Rˣ` indexed by `e : E` with `τ_1 = 1`, and the compatibility
`σ_{a+b}(e₁, e₂) τ_{e₁e₂}(a, b) = σ_a(e₁, e₂) σ_b(e₁, e₂) τ_{e₁}(a, b) τ_{e₂}(a, b)`. -/
structure DoubleTwistDatum where
  /-- The twist of the comultiplication: `σ m e₁ e₂ = σ_m(e₁, e₂)`. -/
  σ : M → E → E → Rˣ
  /-- The twist of the multiplication: `τ e a b = τ_e(a, b)`. -/
  τ : E → M → M → Rˣ
  σ_one_left : ∀ m e, σ m 1 e = 1
  σ_one_right : ∀ m e, σ m e 1 = 1
  σ_cocycle : ∀ m e₁ e₂ e₃, σ m e₁ e₂ * σ m (e₁ * e₂) e₃ = σ m e₂ e₃ * σ m e₁ (e₂ * e₃)
  isSymmetricCocycle_τ : ∀ e, IsSymmetricCocycle fun a b => (τ e a b : R)
  τ_one : ∀ a b, τ 1 a b = 1
  compat : ∀ a b e₁ e₂,
    σ (a + b) e₁ e₂ * τ (e₁ * e₂) a b = σ a e₁ e₂ * σ b e₁ e₂ * τ e₁ a b * τ e₂ a b

end Datum

namespace DoubleTwistDatum

variable {R : Type u} [CommRing R] {M : Type v} [AddMonoid M] {E : Type x} [Group E]

/-- The normalization of the cocycle `τ_e` gives `τ_e(0, 0) = 1`. -/
theorem τ_zero_zero (D : DoubleTwistDatum R M E) (e : E) : D.τ e 0 0 = 1 :=
  Units.ext ((D.isSymmetricCocycle_τ e).zero_left 0)

/-- The compatibility at `a = b = 0` gives `σ_0(e₁, e₂) = σ_0(e₁, e₂)²`, so `σ_0 = 1`. -/
theorem σ_zero (D : DoubleTwistDatum R M E) (e₁ e₂ : E) : D.σ 0 e₁ e₂ = 1 := by
  have h := D.compat 0 0 e₁ e₂
  rw [D.τ_zero_zero, D.τ_zero_zero, D.τ_zero_zero, add_zero, mul_one, mul_one, mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

end DoubleTwistDatum

section AntipodeScalar

variable {E : Type x} [AddGroup M] [Group E]

/-- The scalar `κ_m(e) = (σ_m(e⁻¹, e) τ_e(-m, m))⁻¹` of the antipode. -/
def DoubleTwistDatum.antipodeScalar (D : DoubleTwistDatum R M E) (m : M) (e : E) : Rˣ :=
  (D.σ m e⁻¹ e * D.τ e (-m) m)⁻¹

end AntipodeScalar

section DoubleTwist

variable [AddCommGroup M] {H : Type w} [CommRing H] [HopfAlgebra R H]
  (r : H →ₐc[R] AddMonoidAlgebra R M) {E : Type x} [Group E] (D : DoubleTwistDatum R M E)

/-- The central double twist: the `R`-module of functions `E → H`, with the fibrewise twisted
product `(F ⋆ G)(e) = twistMul (coaction r) τ_e (F e) (G e)`. -/
@[nolint unusedArguments]
def DoubleTwist (_r : H →ₐc[R] AddMonoidAlgebra R M) (_D : DoubleTwistDatum R M E) :
    Type (max x w) :=
  E → H

namespace DoubleTwist

instance : AddCommGroup (DoubleTwist r D) :=
  inferInstanceAs (AddCommGroup (E → H))

instance : Module R (DoubleTwist r D) :=
  inferInstanceAs (Module R (E → H))

instance : CommRing (DoubleTwist r D) :=
  { (inferInstance : AddCommGroup (DoubleTwist r D)) with
    mul := fun F G e => twistMul (coaction r) (fun a b => (D.τ e a b : R)) (F e) (G e)
    one := fun _ => (1 : H)
    mul_assoc := fun F G K => funext fun e =>
      twistMul_assoc (isComodule_coaction r) (D.isSymmetricCocycle_τ e).toIsNormalizedCocycle
        (F e) (G e) (K e)
    one_mul := fun F => funext fun e =>
      one_twistMul (isComodule_coaction r) (D.isSymmetricCocycle_τ e).toIsNormalizedCocycle
        (F e)
    mul_one := fun F => funext fun e =>
      twistMul_one (isComodule_coaction r) (D.isSymmetricCocycle_τ e).toIsNormalizedCocycle
        (F e)
    left_distrib := fun F G K => funext fun e =>
      map_add (twistMul (coaction r) (fun a b => (D.τ e a b : R)) (F e)) (G e) (K e)
    right_distrib := fun F G K => funext fun e =>
      LinearMap.map_add₂ (twistMul (coaction r) (fun a b => (D.τ e a b : R))) (F e) (G e) (K e)
    zero_mul := fun F => funext fun e =>
      LinearMap.map_zero₂ (twistMul (coaction r) (fun a b => (D.τ e a b : R))) (F e)
    mul_zero := fun F => funext fun e =>
      map_zero (twistMul (coaction r) (fun a b => (D.τ e a b : R)) (F e))
    mul_comm := fun F G => funext fun e =>
      twistMul_comm (isComodule_coaction r) (D.isSymmetricCocycle_τ e).symm (F e) (G e) }

instance : Algebra R (DoubleTwist r D) :=
  Algebra.ofModule
    (fun c F G => funext fun e =>
      LinearMap.map_smul₂ (twistMul (coaction r) (fun a b => (D.τ e a b : R))) c (F e) (G e))
    (fun c F G => funext fun e =>
      map_smul (twistMul (coaction r) (fun a b => (D.τ e a b : R)) (F e)) c (G e))

end DoubleTwist

/-- The evaluation `F ↦ F(e)` at the fibre over `e`. -/
def evalFibre (e : E) : DoubleTwist r D →ₗ[R] H :=
  LinearMap.proj (R := R) (φ := fun _ : E => H) e

@[ext]
theorem DoubleTwist.ext {F G : DoubleTwist r D}
    (h : ∀ e, evalFibre r D e F = evalFibre r D e G) : F = G :=
  funext h

theorem evalFibre_mul (e : E) (F G : DoubleTwist r D) :
    evalFibre r D e (F * G) =
      twistMul (coaction r) (fun a b => (D.τ e a b : R)) (evalFibre r D e F)
        (evalFibre r D e G) :=
  rfl

theorem evalFibre_one (e : E) : evalFibre r D e 1 = 1 :=
  rfl

/-- The counit `ε(F) = ε_H(F(1))`. -/
def doubleTwistCounit : DoubleTwist r D →ₗ[R] R :=
  Coalgebra.counit (R := R) (A := H) ∘ₗ evalFibre r D 1

variable [DecidableEq E]

/-- The inclusion `ι_e : H → DoubleTwist r D` of the fibre over `e`. -/
def ofFibre (e : E) : H →ₗ[R] DoubleTwist r D :=
  LinearMap.single R (fun _ : E => H) e

theorem evalFibre_ofFibre (e e' : E) (x : H) :
    evalFibre r D e' (ofFibre r D e x) = Pi.single (M := fun _ : E => H) e x e' :=
  rfl

theorem evalFibre_ofFibre_same (e : E) (x : H) : evalFibre r D e (ofFibre r D e x) = x := by
  rw [evalFibre_ofFibre, Pi.single_eq_same]

theorem evalFibre_ofFibre_of_ne {e e' : E} (h : e ≠ e') (x : H) :
    evalFibre r D e' (ofFibre r D e x) = 0 := by
  simp [evalFibre_ofFibre, Ne.symm h]

theorem sum_ofFibre_evalFibre [Fintype E] (F : DoubleTwist r D) :
    ∑ e, ofFibre r D e (evalFibre r D e F) = F := by
  ext e'
  simp [map_sum, evalFibre_ofFibre, Pi.single_apply]

theorem ofFibre_mul_ofFibre_same (e : E) (x y : H) :
    ofFibre r D e x * ofFibre r D e y =
      ofFibre r D e (twistMul (coaction r) (fun a b => (D.τ e a b : R)) x y) := by
  ext e'
  rw [evalFibre_mul, evalFibre_ofFibre, evalFibre_ofFibre, evalFibre_ofFibre]
  by_cases h : e' = e
  · subst h
    simp only [Pi.single_eq_same]
  · simp [h]

theorem ofFibre_mul_ofFibre_of_ne {e e' : E} (h : e ≠ e') (x y : H) :
    ofFibre r D e x * ofFibre r D e' y = 0 := by
  ext i
  rw [evalFibre_mul, evalFibre_ofFibre, evalFibre_ofFibre, map_zero]
  by_cases hi : i = e
  · subst hi
    simp [h]
  · simp [Pi.single_apply, hi]

theorem one_eq_sum_ofFibre [Fintype E] : (1 : DoubleTwist r D) = ∑ e, ofFibre r D e 1 := by
  ext e'
  simp [evalFibre_one, map_sum, evalFibre_ofFibre, Pi.single_apply]

theorem doubleTwistCounit_ofFibre (e : E) (x : H) :
    doubleTwistCounit r D (ofFibre r D e x) =
      if e = 1 then Coalgebra.counit (R := R) (A := H) x else 0 := by
  rw [doubleTwistCounit, LinearMap.comp_apply]
  split_ifs with h
  · subst h
    rw [evalFibre_ofFibre_same]
  · rw [evalFibre_ofFibre_of_ne r D h, map_zero]

variable [Fintype E]

/-- The twisted comultiplication
`Δ F = ∑_{e₁, e₂} ∑_m σ_m(e₁, e₂) (ι_{e₁} ⊗ ι_{e₂}) Δ_H(F(e₁ e₂)_m)`. -/
def doubleTwistComul : DoubleTwist r D →ₗ[R] DoubleTwist r D ⊗[R] DoubleTwist r D :=
  ∑ e₁ : E, ∑ e₂ : E, TensorProduct.map (ofFibre r D e₁) (ofFibre r D e₂) ∘ₗ
    Coalgebra.comul (R := R) (A := H) ∘ₗ
      weightScale (coaction r).toLinearMap (fun m => (D.σ m e₁ e₂ : R)) ∘ₗ
        evalFibre r D (e₁ * e₂)

/-- The twisted antipode `S(F)(e) = ∑_m κ_m(e) S_H(F(e⁻¹)_m)`. -/
def doubleTwistAntipode : DoubleTwist r D →ₗ[R] DoubleTwist r D :=
  ∑ e : E, ofFibre r D e ∘ₗ HopfAlgebra.antipode R (A := H) ∘ₗ
    weightScale (coaction r).toLinearMap (fun m => (D.antipodeScalar m e : R)) ∘ₗ
      evalFibre r D e⁻¹

theorem doubleTwistComul_ofFibre_of_mem (e : E) {m : M} {x : H}
    (hx : x ∈ weightSubmodule (coaction r).toLinearMap m) :
    doubleTwistComul r D (ofFibre r D e x) =
      ∑ e₁ : E, (D.σ m e₁ (e₁⁻¹ * e) : R) •
        TensorProduct.map (ofFibre r D e₁) (ofFibre r D (e₁⁻¹ * e))
          (Coalgebra.comul (R := R) x) := by
  rw [doubleTwistComul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single (e₁⁻¹ * e)]
  · simp only [LinearMap.comp_apply, mul_inv_cancel_left, evalFibre_ofFibre_same,
      weightScale_of_mem _ _ hx, map_smul]
  · intro e₂ _ he₂
    have hne : e ≠ e₁ * e₂ := fun h => he₂ (by rw [h, inv_mul_cancel_left])
    simp only [LinearMap.comp_apply, evalFibre_ofFibre_of_ne r D hne, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coalgebra axioms for `doubleTwistComul` and `doubleTwistCounit`, in the form of the
fields of `Coalgebra`. -/
structure IsDoubleTwistCoalgebra : Prop where
  coassoc : TensorProduct.assoc R (DoubleTwist r D) (DoubleTwist r D) (DoubleTwist r D) ∘ₗ
      (doubleTwistComul r D).rTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D =
    (doubleTwistComul r D).lTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D
  rTensor_counit_comp_comul :
    (doubleTwistCounit r D).rTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D =
      TensorProduct.mk R R (DoubleTwist r D) 1
  lTensor_counit_comp_comul :
    (doubleTwistCounit r D).lTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D =
      (TensorProduct.mk R (DoubleTwist r D) R).flip 1

/-- The comultiplication and the counit are unital and multiplicative. -/
structure IsDoubleTwistBialgebra : Prop where
  counit_one : doubleTwistCounit r D 1 = 1
  counit_mul : ∀ F G, doubleTwistCounit r D (F * G) =
    doubleTwistCounit r D F * doubleTwistCounit r D G
  comul_one : doubleTwistComul r D 1 = 1
  comul_mul : ∀ F G, doubleTwistComul r D (F * G) =
    doubleTwistComul r D F * doubleTwistComul r D G

/-- The antipode axioms for `doubleTwistAntipode`, in the form of the fields of
`HopfAlgebra`. -/
structure IsDoubleTwistAntipode : Prop where
  mul_antipode_rTensor_comul :
    LinearMap.mul' R (DoubleTwist r D) ∘ₗ
        (doubleTwistAntipode r D).rTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D =
      Algebra.linearMap R (DoubleTwist r D) ∘ₗ doubleTwistCounit r D
  mul_antipode_lTensor_comul :
    LinearMap.mul' R (DoubleTwist r D) ∘ₗ
        (doubleTwistAntipode r D).lTensor (DoubleTwist r D) ∘ₗ doubleTwistComul r D =
      Algebra.linearMap R (DoubleTwist r D) ∘ₗ doubleTwistCounit r D

variable {r D}

/-- The coalgebra structure on `DoubleTwist r D` given the coalgebra axioms. -/
@[reducible]
def DoubleTwist.coalgebra (h : IsDoubleTwistCoalgebra r D) : Coalgebra R (DoubleTwist r D) where
  comul := doubleTwistComul r D
  counit := doubleTwistCounit r D
  coassoc := h.coassoc
  rTensor_counit_comp_comul := h.rTensor_counit_comp_comul
  lTensor_counit_comp_comul := h.lTensor_counit_comp_comul

/-- The bialgebra structure on `DoubleTwist r D` given the coalgebra and bialgebra axioms. -/
@[reducible]
def DoubleTwist.bialgebra (h₁ : IsDoubleTwistCoalgebra r D) (h₂ : IsDoubleTwistBialgebra r D) :
    Bialgebra R (DoubleTwist r D) :=
  letI := DoubleTwist.coalgebra h₁
  Bialgebra.mk' R (DoubleTwist r D) h₂.counit_one (h₂.counit_mul _ _) h₂.comul_one
    (h₂.comul_mul _ _)

/-- The Hopf algebra structure on `DoubleTwist r D` given the coalgebra, bialgebra and
antipode axioms. -/
@[reducible]
def DoubleTwist.hopfAlgebra (h₁ : IsDoubleTwistCoalgebra r D)
    (h₂ : IsDoubleTwistBialgebra r D) (h₃ : IsDoubleTwistAntipode r D) :
    HopfAlgebra R (DoubleTwist r D) :=
  letI := DoubleTwist.bialgebra h₁ h₂
  { antipode := doubleTwistAntipode r D
    mul_antipode_rTensor_comul := h₃.mul_antipode_rTensor_comul
    mul_antipode_lTensor_comul := h₃.mul_antipode_lTensor_comul }

end DoubleTwist

/-- For a central bialgebra homomorphism `r : H → R[M]` and twisting data `D`, the twisted
comultiplication and counit satisfy the coalgebra axioms. -/
def DoubleTwistCoalgebraStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] (H : Type w) [CommRing H]
    [HopfAlgebra R H] (E : Type x) [Group E] [Fintype E] [DecidableEq E]
    (r : H →ₐc[R] AddMonoidAlgebra R M), IsCentral r →
      ∀ D : DoubleTwistDatum R M E, IsDoubleTwistCoalgebra r D

/-- For a central bialgebra homomorphism `r : H → R[M]` and twisting data `D`, the twisted
comultiplication and counit are unital and multiplicative for the twisted product. -/
def DoubleTwistBialgebraStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] (H : Type w) [CommRing H]
    [HopfAlgebra R H] (E : Type x) [Group E] [Fintype E] [DecidableEq E]
    (r : H →ₐc[R] AddMonoidAlgebra R M), IsCentral r →
      ∀ D : DoubleTwistDatum R M E, IsDoubleTwistBialgebra r D

/-- For a central bialgebra homomorphism `r : H → R[M]` and twisting data `D`, the twisted
antipode satisfies the antipode axioms for the twisted product and comultiplication. -/
def DoubleTwistAntipodeStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] (H : Type w) [CommRing H]
    [HopfAlgebra R H] (E : Type x) [Group E] [Fintype E] [DecidableEq E]
    (r : H →ₐc[R] AddMonoidAlgebra R M), IsCentral r →
      ∀ D : DoubleTwistDatum R M E, IsDoubleTwistAntipode r D

end Langlands.RingTheory.GroupAlgebraComodule
