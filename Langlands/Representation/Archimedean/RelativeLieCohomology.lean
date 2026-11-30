import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Relative Lie algebra cohomology

For a Lie algebra `𝔤` over a commutative ring `R`, a Lie subalgebra `𝔨` and a
representation `π : 𝔤 → End_R(V)`, the relative cochains of degree `q` are the alternating
`q`-linear maps `f : 𝔤^q → V` that vanish when one argument lies in `𝔨` and that are
`𝔨`-equivariant, that is, the elements of `Hom_𝔨(Λ^q(𝔤/𝔨), V)`. The relative cohomology
`H^q(𝔤, 𝔨; V)` is the cohomology of these cochains under the Chevalley–Eilenberg
differential (Borel–Wallach, *Continuous cohomology, discrete subgroups, and
representations of reductive groups*, I.1.1–1.2; Vogan–Zuckerman 1984, Definition 3.1,
printed p. 63). This file
defines the differential, the relative cocycles and coboundaries and their quotient, and the
tensor product `V ⊗ W` of two representations. See `RelativeLieCohomology.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uR uL uV uW

variable {R : Type uR} [CommRing R] {L : Type uL} [LieRing L] [LieAlgebra R L]
  {V : Type uV} [AddCommGroup V] [Module R V]

/-- The Chevalley–Eilenberg differential of an alternating `q`-linear map `f : 𝔤^q → V`,
as a function of `q + 1` arguments:

`(d f)(x₀, …, x_q) = ∑_j (-1)^j π(x_j) f(x₀, …, x̂_j, …, x_q)
  + ∑_{i < j} (-1)^j f(x₀, …, x_{i-1}, [x_i, x_j], x_{i+1}, …, x̂_j, …, x_q)`.

Moving `[x_i, x_j]` to the front of the second kind of term multiplies it by `(-1)^i`, so
the formula is the usual `∑_{i < j} (-1)^{i+j} f([x_i, x_j], x₀, …, x̂_i, …, x̂_j, …, x_q)`
for alternating `f`. -/
def chevalleyEilenbergDifferential (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ) :
    (L [⋀^Fin q]→ₗ[R] V) →ₗ[R] ((Fin (q + 1) → L) → V) where
  toFun f x :=
    (∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) • π (x j) (f (Fin.removeNth j x))) +
      ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
        ((-1 : ℤ) ^ (j : ℕ)) • f (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆)
  map_add' f g := by
    funext x
    simp only [add_apply, map_add, smul_add, Finset.sum_add_distrib,
      Pi.add_apply]
    abel
  map_smul' c f := by
    funext x
    simp only [smul_apply, map_smul, smul_comm _ c, Finset.smul_sum,
      RingHom.id_apply, Pi.smul_apply, smul_add]

theorem chevalleyEilenbergDifferential_apply (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ)
    (f : L [⋀^Fin q]→ₗ[R] V) (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q f x =
      (∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) • π (x j) (f (Fin.removeNth j x))) +
        ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
          ((-1 : ℤ) ^ (j : ℕ)) • f (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆) :=
  rfl

/-- The relative cochains `C^q(𝔤, 𝔨; V) = Hom_𝔨(Λ^q(𝔤/𝔨), V)`: the alternating `q`-linear
maps `f : 𝔤^q → V` that vanish when one argument lies in `𝔨` and satisfy
`π(y) f(x₀, …, x_{q-1}) = ∑_i f(x₀, …, [y, x_i], …, x_{q-1})` for every `y ∈ 𝔨`. -/
def relativeCochains (π : L →ₗ⁅R⁆ Module.End R V) (k : LieSubalgebra R L) (q : ℕ) :
    Submodule R (L [⋀^Fin q]→ₗ[R] V) where
  carrier := {f | (∀ (x : Fin q → L) (i : Fin q), x i ∈ k → f x = 0) ∧
    ∀ y ∈ k, ∀ x : Fin q → L, π y (f x) = ∑ i : Fin q, f (Function.update x i ⁅y, x i⁆)}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun x i hx => ?_, fun y hy x => ?_⟩
    · simp [hf.1 x i hx, hg.1 x i hx]
    · simp [hf.2 y hy x, hg.2 y hy x, Finset.sum_add_distrib]
  smul_mem' c f hf := by
    refine ⟨fun x i hx => ?_, fun y hy x => ?_⟩
    · simp [hf.1 x i hx]
    · simp [hf.2 y hy x, Finset.smul_sum]

/-- The relative cocycles of degree `q`: relative cochains whose Chevalley–Eilenberg
differential vanishes. -/
def relativeCocycles (π : L →ₗ⁅R⁆ Module.End R V) (k : LieSubalgebra R L) (q : ℕ) :
    Submodule R (L [⋀^Fin q]→ₗ[R] V) :=
  relativeCochains π k q ⊓ LinearMap.ker (chevalleyEilenbergDifferential π q)

/-- The relative coboundaries of degree `q`, as a submodule of the relative cocycles: none
but `0` in degree `0`, and in degree `q + 1` the cocycles that are the differential of a
relative cochain of degree `q`. -/
def relativeCoboundaries (π : L →ₗ⁅R⁆ Module.End R V) (k : LieSubalgebra R L) :
    (q : ℕ) → Submodule R (relativeCocycles π k q)
  | 0 => ⊥
  | q + 1 =>
    { carrier := {z | ∃ h ∈ relativeCochains π k q,
        chevalleyEilenbergDifferential π q h = ⇑(z : L [⋀^Fin (q + 1)]→ₗ[R] V)}
      zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
      add_mem' := by
        rintro z w ⟨h, hh, hz⟩ ⟨h', hh', hw⟩
        exact ⟨h + h', Submodule.add_mem _ hh hh', by simp [hz, hw]⟩
      smul_mem' := by
        rintro c z ⟨h, hh, hz⟩
        exact ⟨c • h, Submodule.smul_mem _ c hh, by simp [hz]⟩ }

/-- The relative Lie algebra cohomology `H^q(𝔤, 𝔨; V)`: relative cocycles modulo relative
coboundaries. -/
abbrev relativeLieAlgebraCohomology (π : L →ₗ⁅R⁆ Module.End R V) (k : LieSubalgebra R L)
    (q : ℕ) : Type _ :=
  relativeCocycles π k q ⧸ relativeCoboundaries π k q

variable {W : Type uW} [AddCommGroup W] [Module R W]

/-- The tensor product of two representations of a Lie algebra: `x ∈ 𝔤` acts on `V ⊗ W` by
`π(x) ⊗ 1 + 1 ⊗ σ(x)`. -/
def lieTensorRepresentation (π : L →ₗ⁅R⁆ Module.End R V) (σ : L →ₗ⁅R⁆ Module.End R W) :
    L →ₗ⁅R⁆ Module.End R (V ⊗[R] W) where
  toFun x := (π x).rTensor W + (σ x).lTensor V
  map_add' x y := by
    simp only [map_add, LinearMap.rTensor_add, LinearMap.lTensor_add]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, smul_add,
      RingHom.id_apply]
  map_lie' {x y} := by
    apply TensorProduct.ext'
    intro v w
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

@[simp]
theorem lieTensorRepresentation_tmul (π : L →ₗ⁅R⁆ Module.End R V)
    (σ : L →ₗ⁅R⁆ Module.End R W) (x : L) (v : V) (w : W) :
    lieTensorRepresentation π σ x (v ⊗ₜ w) = π x v ⊗ₜ w + v ⊗ₜ σ x w :=
  rfl

end Langlands.Archimedean
