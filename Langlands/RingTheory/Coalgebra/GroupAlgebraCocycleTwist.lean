import Langlands.RingTheory.Coalgebra.GroupAlgebraComodule

/-! # Twisting a comodule algebra over a group algebra by a 2-cocycle

Let `R` be a commutative ring, `M` an additive monoid, `A` an `R`-algebra and
`ζ : A → R[M] ⊗ A` an algebra homomorphism that is a coaction, so that `A` is `M`-graded by
the weight submodules `A_m` (module `Langlands.RingTheory.Coalgebra.GroupAlgebraComodule`).
For a function `σ : M → M → R` the twisted product is

  `x ⋆ y = ∑_{m, m'} σ(m, m') x_m y_{m'}`,

where `x_m` is the component of `x` of weight `m`.

* `IsNormalizedCocycle σ`: `σ(0, m) = σ(m, 0) = 1` and
  `σ(m₁, m₂) σ(m₁ + m₂, m₃) = σ(m₂, m₃) σ(m₁, m₂ + m₃)`; `IsSymmetricCocycle σ` adds
  `σ(m, m') = σ(m', m)`. `IsNormalizedCocycle.of_bimultiplicative`: a function that is
  multiplicative in each variable and satisfies `σ(0, m) = σ(m, 0) = 1` for every `m` is a
  normalized cocycle.
* `twistMul ζ σ : A →ₗ[R] A →ₗ[R] A`, the twisted product, with `twistMul_of_mem`:
  `x ⋆ y = σ(m, m') x y` for `x` of weight `m` and `y` of weight `m'`.
* `twistMul_assoc`, `one_twistMul`, `twistMul_one` for a normalized cocycle and
  `twistMul_comm` for a symmetric `σ` on a commutative `A`.
* `CocycleTwist ζ σ hζ hσ`: a copy of a commutative `A` with the twisted product, a commutative
  `R`-algebra, for a symmetric normalized cocycle `σ`; `toCocycleTwist` is the identity
  `R`-linear equivalence `A ≃ CocycleTwist ζ σ hζ hσ`.

When `σ` is the constant function `1`, `x ⋆ y = x y` (`twistMul_one_cocycle`).
-/

noncomputable section

universe u v w

open TensorProduct

namespace Langlands.RingTheory.GroupAlgebraComodule

variable {R : Type u} [CommRing R] {M : Type v}

section Induction

variable {V : Type w} [AddCommMonoid V] [Module R V] {ζ : V →ₗ[R] AddMonoidAlgebra R M ⊗[R] V}

/-- To prove a property closed under `0` and addition for every vector of a comodule, it
suffices to prove it for vectors of a single weight. -/
theorem induction_on_weights (hζ : IsComodule ζ) {P : V → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmem : ∀ m, ∀ x ∈ weightSubmodule ζ m, P x) (x : V) : P x := by
  rw [← sum_components hζ x]
  exact Finset.sum_induction _ P hadd h0 fun m _ => hmem m _ (components_apply_mem hζ x m)

end Induction

section Cocycle

variable [AddMonoid M]

/-- A normalized 2-cocycle `σ : M × M → R`; its values need not be units. -/
structure IsNormalizedCocycle (σ : M → M → R) : Prop where
  /-- `σ(0, m) = 1`. -/
  zero_left : ∀ m, σ 0 m = 1
  /-- `σ(m, 0) = 1`. -/
  zero_right : ∀ m, σ m 0 = 1
  /-- The 2-cocycle identity `σ(m₁, m₂) σ(m₁ + m₂, m₃) = σ(m₂, m₃) σ(m₁, m₂ + m₃)`. -/
  cocycle : ∀ m₁ m₂ m₃, σ m₁ m₂ * σ (m₁ + m₂) m₃ = σ m₂ m₃ * σ m₁ (m₂ + m₃)

/-- A symmetric normalized 2-cocycle. -/
structure IsSymmetricCocycle (σ : M → M → R) : Prop extends IsNormalizedCocycle σ where
  /-- `σ(m, m') = σ(m', m)`. -/
  symm : ∀ m m', σ m m' = σ m' m

/-- A function that is multiplicative in each variable and satisfies `σ(0, m) = σ(m, 0) = 1`
for every `m` is a normalized 2-cocycle. The two normalization hypotheses are needed because
the values need not be units: a constant nonunit idempotent value is multiplicative in each
variable. -/
theorem IsNormalizedCocycle.of_bimultiplicative {σ : M → M → R}
    (hl : ∀ m₁ m₂ m₃, σ (m₁ + m₂) m₃ = σ m₁ m₃ * σ m₂ m₃)
    (hr : ∀ m₁ m₂ m₃, σ m₁ (m₂ + m₃) = σ m₁ m₂ * σ m₁ m₃)
    (h0l : ∀ m, σ 0 m = 1) (h0r : ∀ m, σ m 0 = 1) : IsNormalizedCocycle σ where
  zero_left := h0l
  zero_right := h0r
  cocycle m₁ m₂ m₃ := by
    rw [hl, hr]
    ring

/-- The constant function `1` is a symmetric normalized 2-cocycle. -/
theorem isSymmetricCocycle_one : IsSymmetricCocycle (fun _ _ : M => (1 : R)) where
  zero_left _ := rfl
  zero_right _ := rfl
  cocycle _ _ _ := rfl
  symm _ _ := rfl

end Cocycle

section TwistMul

variable [AddMonoid M] {A : Type w} [Ring A] [Algebra R A]
  (ζ : A →ₐ[R] AddMonoidAlgebra R M ⊗[R] A) (σ : M → M → R)

variable (A) in
/-- The bilinear map `(f, g) ↦ ∑_{m, m'} σ(m, m') f(m) g(m')` on finitely supported
functions `M →₀ A`. -/
def cocycleMul : (M →₀ A) →ₗ[R] (M →₀ A) →ₗ[R] A :=
  Finsupp.lsum R fun m =>
    (Finsupp.lsum R : (M → A →ₗ[R] A) ≃ₗ[R] ((M →₀ A) →ₗ[R] A)).toLinearMap ∘ₗ
      LinearMap.pi fun m' => σ m m' • LinearMap.mul R A

omit [AddMonoid M] in
theorem cocycleMul_apply (f g : M →₀ A) :
    cocycleMul A σ f g = f.sum fun m a => g.sum fun m' b => σ m m' • (a * b) := by
  simp [cocycleMul, Finsupp.lsum_apply, LinearMap.finsupp_sum_apply, LinearMap.smul_apply]
  rfl

/-- The twisted product `x ⋆ y = ∑_{m, m'} σ(m, m') x_m y_{m'}`. -/
def twistMul : A →ₗ[R] A →ₗ[R] A :=
  (cocycleMul A σ).compl₁₂ (components ζ.toLinearMap) (components ζ.toLinearMap)

theorem twistMul_apply (x y : A) :
    twistMul ζ σ x y = (components ζ.toLinearMap x).sum fun m a =>
      (components ζ.toLinearMap y).sum fun m' b => σ m m' • (a * b) := by
  rw [twistMul, LinearMap.compl₁₂_apply, cocycleMul_apply]

variable {ζ σ}

theorem twistMul_of_mem {m m' : M} {x y : A} (hx : x ∈ weightSubmodule ζ.toLinearMap m)
    (hy : y ∈ weightSubmodule ζ.toLinearMap m') : twistMul ζ σ x y = σ m m' • (x * y) := by
  rw [twistMul_apply, components_of_mem _ hx, components_of_mem _ hy,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

theorem twistMul_mem {m m' : M} {x y : A} (hx : x ∈ weightSubmodule ζ.toLinearMap m)
    (hy : y ∈ weightSubmodule ζ.toLinearMap m') :
    twistMul ζ σ x y ∈ weightSubmodule ζ.toLinearMap (m + m') := by
  rw [twistMul_of_mem hx hy]
  exact Submodule.smul_mem _ _ (mul_mem_weightSubmodule ζ hx hy)

theorem twistMul_one_cocycle (hζ : IsComodule ζ.toLinearMap) (x y : A) :
    twistMul ζ (fun _ _ => (1 : R)) x y = x * y := by
  revert y
  refine induction_on_weights hζ (P := fun x => ∀ y, twistMul ζ _ x y = x * y)
    (fun y => by simp) (fun x₁ x₂ h₁ h₂ y => by simp only [map_add, LinearMap.add_apply, h₁,
      h₂, add_mul]) (fun m x hx y => ?_) x
  refine induction_on_weights hζ (P := fun y => twistMul ζ _ x y = x * y) (by simp)
    (fun y₁ y₂ h₁ h₂ => by simp only [map_add, h₁, h₂, mul_add]) (fun m' y hy => ?_) y
  rw [twistMul_of_mem hx hy, one_smul]

theorem twistMul_assoc (hζ : IsComodule ζ.toLinearMap) (hσ : IsNormalizedCocycle σ)
    (x y z : A) :
    twistMul ζ σ (twistMul ζ σ x y) z = twistMul ζ σ x (twistMul ζ σ y z) := by
  have hom : ∀ {m₁ m₂ m₃ : M} {x y z : A}, x ∈ weightSubmodule ζ.toLinearMap m₁ →
      y ∈ weightSubmodule ζ.toLinearMap m₂ → z ∈ weightSubmodule ζ.toLinearMap m₃ →
      twistMul ζ σ (twistMul ζ σ x y) z = twistMul ζ σ x (twistMul ζ σ y z) := by
    intro m₁ m₂ m₃ x y z hx hy hz
    rw [twistMul_of_mem (twistMul_mem hx hy) hz, twistMul_of_mem hx (twistMul_mem hy hz),
      twistMul_of_mem hx hy, twistMul_of_mem hy hz, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_smul, mul_assoc, mul_comm (σ (m₁ + m₂) m₃), hσ.cocycle, mul_comm]
  revert y z
  refine induction_on_weights hζ
    (P := fun x => ∀ y z, twistMul ζ σ (twistMul ζ σ x y) z = twistMul ζ σ x (twistMul ζ σ y z))
    (fun y z => by simp) (fun x₁ x₂ h₁ h₂ y z => by
      simp only [map_add, LinearMap.add_apply, h₁, h₂]) (fun m₁ x hx y z => ?_) x
  revert z
  refine induction_on_weights hζ
    (P := fun y => ∀ z, twistMul ζ σ (twistMul ζ σ x y) z = twistMul ζ σ x (twistMul ζ σ y z))
    (fun z => by simp) (fun y₁ y₂ h₁ h₂ z => by
      simp only [map_add, LinearMap.add_apply, h₁, h₂]) (fun m₂ y hy z => ?_) y
  refine induction_on_weights hζ
    (P := fun z => twistMul ζ σ (twistMul ζ σ x y) z = twistMul ζ σ x (twistMul ζ σ y z))
    (by simp) (fun z₁ z₂ h₁ h₂ => by simp only [map_add, h₁, h₂]) (fun m₃ z hz => ?_) z
  exact hom hx hy hz

theorem one_twistMul (hζ : IsComodule ζ.toLinearMap) (hσ : IsNormalizedCocycle σ) (x : A) :
    twistMul ζ σ 1 x = x := by
  refine induction_on_weights hζ (P := fun x => twistMul ζ σ 1 x = x) (by simp)
    (fun x₁ x₂ h₁ h₂ => by simp only [map_add, h₁, h₂]) (fun m x hx => ?_) x
  rw [twistMul_of_mem (one_mem_weightSubmodule ζ) hx, hσ.zero_left, one_smul, one_mul]

theorem twistMul_one (hζ : IsComodule ζ.toLinearMap) (hσ : IsNormalizedCocycle σ) (x : A) :
    twistMul ζ σ x 1 = x := by
  refine induction_on_weights hζ (P := fun x => twistMul ζ σ x 1 = x) (by simp)
    (fun x₁ x₂ h₁ h₂ => by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    (fun m x hx => ?_) x
  rw [twistMul_of_mem hx (one_mem_weightSubmodule ζ), hσ.zero_right, one_smul, mul_one]

end TwistMul

section Commutative

variable [AddMonoid M] {A : Type w} [CommRing A] [Algebra R A]
  {ζ : A →ₐ[R] AddMonoidAlgebra R M ⊗[R] A} {σ : M → M → R}

theorem twistMul_comm (hζ : IsComodule ζ.toLinearMap) (hσ : ∀ m m', σ m m' = σ m' m)
    (x y : A) : twistMul ζ σ x y = twistMul ζ σ y x := by
  revert y
  refine induction_on_weights hζ (P := fun x => ∀ y, twistMul ζ σ x y = twistMul ζ σ y x)
    (fun y => by simp) (fun x₁ x₂ h₁ h₂ y => by
      simp only [map_add, LinearMap.add_apply, h₁, h₂]) (fun m x hx y => ?_) x
  refine induction_on_weights hζ (P := fun y => twistMul ζ σ x y = twistMul ζ σ y x) (by simp)
    (fun y₁ y₂ h₁ h₂ => by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    (fun m' y hy => ?_) y
  rw [twistMul_of_mem hx hy, twistMul_of_mem hy hx, hσ, mul_comm x y]

variable (ζ σ) in
/-- The commutative `R`-algebra obtained from `A` by twisting the product by a symmetric
normalized cocycle `σ`: a copy of `A` with the product `twistMul ζ σ`. -/
@[nolint unusedArguments]
def CocycleTwist (_hζ : IsComodule ζ.toLinearMap) (_hσ : IsSymmetricCocycle σ) : Type w := A

variable (hζ : IsComodule ζ.toLinearMap) (hσ : IsSymmetricCocycle σ)

namespace CocycleTwist

instance : AddCommGroup (CocycleTwist ζ σ hζ hσ) :=
  inferInstanceAs (AddCommGroup A)

instance : Module R (CocycleTwist ζ σ hζ hσ) :=
  inferInstanceAs (Module R A)

instance : CommRing (CocycleTwist ζ σ hζ hσ) :=
  { (inferInstance : AddCommGroup (CocycleTwist ζ σ hζ hσ)) with
    mul := fun x y => twistMul ζ σ (show A from x) (show A from y)
    one := show A from 1
    mul_assoc := fun x y z => twistMul_assoc hζ hσ.toIsNormalizedCocycle x y z
    one_mul := fun x => one_twistMul hζ hσ.toIsNormalizedCocycle x
    mul_one := fun x => twistMul_one hζ hσ.toIsNormalizedCocycle x
    left_distrib := fun x y z => map_add (twistMul ζ σ (show A from x)) y z
    right_distrib := fun x y z => LinearMap.map_add₂ (twistMul ζ σ) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (twistMul ζ σ) x
    mul_zero := fun x => map_zero (twistMul ζ σ (show A from x))
    mul_comm := fun x y => twistMul_comm hζ hσ.symm x y }

instance : Algebra R (CocycleTwist ζ σ hζ hσ) :=
  Algebra.ofModule
    (fun r x y => LinearMap.map_smul₂ (twistMul ζ σ) r x y)
    (fun r x y => map_smul (twistMul ζ σ (show A from x)) r y)

end CocycleTwist

/-- The identity map `A → CocycleTwist ζ σ hζ hσ`, as an `R`-linear equivalence. -/
def toCocycleTwist : A ≃ₗ[R] CocycleTwist ζ σ hζ hσ :=
  LinearEquiv.refl R A

theorem toCocycleTwist_mul (x y : A) :
    toCocycleTwist hζ hσ x * toCocycleTwist hζ hσ y =
      toCocycleTwist hζ hσ (twistMul ζ σ x y) :=
  rfl

theorem toCocycleTwist_mul_of_mem {m m' : M} {x y : A}
    (hx : x ∈ weightSubmodule ζ.toLinearMap m) (hy : y ∈ weightSubmodule ζ.toLinearMap m') :
    toCocycleTwist hζ hσ x * toCocycleTwist hζ hσ y =
      σ m m' • toCocycleTwist hζ hσ (x * y) := by
  rw [toCocycleTwist_mul, twistMul_of_mem hx hy, map_smul]

theorem toCocycleTwist_one : toCocycleTwist hζ hσ 1 = 1 :=
  rfl

theorem algebraMap_cocycleTwist (r : R) :
    algebraMap R (CocycleTwist ζ σ hζ hσ) r = toCocycleTwist hζ hσ (algebraMap R A r) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
    toCocycleTwist_one]

end Commutative

end Langlands.RingTheory.GroupAlgebraComodule
