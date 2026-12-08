import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Zuckerman's tensoring functor on pairs of actions

Let `K` be a group and `L` a complex Lie algebra (in the applications `K` is the maximal compact
subgroup of a real reductive group and `L = 𝔤_ℂ`). A pair of actions on a complex vector space
`X` is a representation `ρ_X : Representation ℂ K X` with a morphism of Lie algebras
`π_X : L →ₗ⁅ℂ⁆ End_ℂ(X)`, the form of the Library's `(𝔤, K)`-modules
(`Langlands.Archimedean.HarishChandraPair.IsGKModule`). This module defines

* `tensorKRepresentation ρ_X ρ_F`, the action `k ↦ ρ_X(k) ⊗ ρ_F(k)` on `X ⊗ F`
  (Mathlib's `Representation.tprod`);
* `tensorLieAction π_X π_F`, the action `Y ↦ π_X(Y) ⊗ 1 + 1 ⊗ π_F(Y)` on `X ⊗ F`, a morphism of
  Lie algebras;
* `generalizedEigenspace π χ`, for `χ` a function on the centre `Z(L)` of `U(L)`: the vectors `v`
  such that each `z ∈ Z(L)` has `(π(z) − χ(z))ⁿ v = 0` for some `n`, `π` extended to `U(L)`;
* `IsTensoringImage (ρ, π) (ρ_X, π_X) (ρ_F, π_F) χ`: some injective linear map `V → X ⊗ F`
  intertwines the actions of `K` and of `L` and has range `generalizedEigenspace χ` of `X ⊗ F`.

For a connected real reductive group, Harish-Chandra modules `X` and a finite-dimensional `F`,
the generalized eigenspace is Knapp's `p_χ(X ⊗ F)` (Knapp 1986, §X.9, Proposition 10.41,
printed p. 375, and printed p. 378). The module proves no comparison.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {X : Type*} [AddCommGroup X] [Module ℂ X] {F : Type*} [AddCommGroup F] [Module ℂ F]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The tensor product of two `K`-actions**, `k ↦ ρ_X(k) ⊗ ρ_F(k)` on `X ⊗ F` (Mathlib's
`Representation.tprod`). -/
def tensorKRepresentation (ρX : Representation ℂ K X) (ρF : Representation ℂ K F) :
    Representation ℂ K (X ⊗[ℂ] F) :=
  Representation.tprod ρX ρF

/-- `ρ_X ⊗ ρ_F` acts on pure tensors factorwise. -/
@[simp]
theorem tensorKRepresentation_tmul (ρX : Representation ℂ K X) (ρF : Representation ℂ K F)
    (k : K) (x : X) (f : F) :
    tensorKRepresentation ρX ρF k (x ⊗ₜ f) = ρX k x ⊗ₜ ρF k f :=
  rfl

/-- **The tensor product of two Lie actions**, `Y ↦ π_X(Y) ⊗ 1 + 1 ⊗ π_F(Y)` on `X ⊗ F`
(Knapp 1986, §X.9, printed p. 378, the module `X ⊗ F`). -/
def tensorLieAction (πX : L →ₗ⁅ℂ⁆ Module.End ℂ X) (πF : L →ₗ⁅ℂ⁆ Module.End ℂ F) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (X ⊗[ℂ] F) where
  toFun Y := TensorProduct.map (πX Y) LinearMap.id + TensorProduct.map LinearMap.id (πF Y)
  map_add' Y Z := by
    ext x f
    simp only [map_add, TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_add, LinearMap.id_apply, TensorProduct.AlgebraTensorModule.curry_apply,
      TensorProduct.curry_apply, LinearMap.coe_restrictScalars]
    abel
  map_smul' c Y := by
    ext x f
    simp only [map_smul, TensorProduct.map_tmul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, RingHom.id_apply, TensorProduct.AlgebraTensorModule.curry_apply,
      TensorProduct.curry_apply, LinearMap.coe_restrictScalars, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add]
  map_lie' {Y Z} := by
    ext x f
    simp only [LieHom.map_lie, Ring.lie_def, TensorProduct.map_tmul, LinearMap.add_apply,
      LinearMap.sub_apply, Module.End.mul_apply, LinearMap.id_apply, map_add,
      TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.coe_restrictScalars, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

/-- `π_X ⊗ 1 + 1 ⊗ π_F` acts on pure tensors by the Leibniz rule. -/
@[simp]
theorem tensorLieAction_tmul (πX : L →ₗ⁅ℂ⁆ Module.End ℂ X) (πF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (Y : L) (x : X) (f : F) :
    tensorLieAction πX πF Y (x ⊗ₜ f) = πX Y x ⊗ₜ f + x ⊗ₜ πF Y f :=
  rfl

/-- **The generalized eigenspace of a central character `χ`**: the vectors `v` such that each
`z` in the centre `Z(L)` of `U(L)` has `(π(z) − χ(z))ⁿ v = 0` for some `n`, where `π` acts on
`U(L)` through `UniversalEnvelopingAlgebra.lift` (the intersection over `z` of Mathlib's
maximal generalized eigenspaces; Knapp 1986, §X.9, Proposition 10.41, printed p. 375). -/
def generalizedEigenspace (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) → ℂ) : Submodule ℂ V :=
  ⨅ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
    (UniversalEnvelopingAlgebra.lift ℂ π (z : UniversalEnvelopingAlgebra ℂ L)).maxGenEigenspace
      (χ z)

/-- `v` lies in the generalized eigenspace of `χ` if and only if each central `z` has
`(π(z) − χ(z))ⁿ v = 0` for some `n`. -/
theorem mem_generalizedEigenspace {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) → ℂ} {v : V} :
    v ∈ generalizedEigenspace π χ ↔
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L), ∃ n : ℕ,
        ((UniversalEnvelopingAlgebra.lift ℂ π (z : UniversalEnvelopingAlgebra ℂ L) -
          χ z • (1 : Module.End ℂ V)) ^ n) v = 0 := by
  simp only [generalizedEigenspace, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]

/-- **The tensoring functor's image** (Zuckerman's `p_χ(X ⊗ F)`; Knapp 1986, §X.9, printed
p. 378): `(ρ, π)` on `V` is isomorphic to the generalized eigenspace of `χ` in
`(X ⊗ F, ρ_X ⊗ ρ_F, π_X ⊗ 1 + 1 ⊗ π_F)`, that is, some injective linear map `T : V → X ⊗ F`
intertwines the actions of `K` and of `L` and has range `generalizedEigenspace χ`. -/
def IsTensoringImage (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρX : Representation ℂ K X) (πX : L →ₗ⁅ℂ⁆ Module.End ℂ X)
    (ρF : Representation ℂ K F) (πF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) → ℂ) : Prop :=
  ∃ T : V →ₗ[ℂ] X ⊗[ℂ] F, Function.Injective T ∧
    (∀ (k : K) (v : V), T (ρ k v) = tensorKRepresentation ρX ρF k (T v)) ∧
    (∀ (Y : L) (v : V), T (π Y v) = tensorLieAction πX πF Y (T v)) ∧
    LinearMap.range T = generalizedEigenspace (tensorLieAction πX πF) χ

end Langlands.RealReductive
