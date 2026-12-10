# A commutative tensor factor acts by a character: proof

Lean module: `Langlands.LinearAlgebra.SimpleTensorModuleCharacterProof`. It
proves the statement `Langlands.LinearAlgebra.SimpleTensorModuleCharacterStatement`
of the module `Langlands.LinearAlgebra.SimpleTensorModuleCharacter`, at its
universe parameters `u v w x`:

```lean
theorem Langlands.LinearAlgebra.simpleTensorModuleCharacter :
    SimpleTensorModuleCharacterStatement.{u, v, w, x}
```

## What is proved

Let `k` be an algebraically closed field, `A` a commutative `k`-algebra, `B`
a `k`-algebra and `M` a simple left `A ⊗[k] B`-module, finite-dimensional
over `k`, with `IsScalarTower k (A ⊗[k] B) M`. Then there is a `k`-algebra
homomorphism `χ : A →ₐ[k] k` with `(a ⊗ 1) • m = χ(a) • m` for all `a`, `m`,
and `M` is a simple `B`-module for the action `b • m = (1 ⊗ b) • m`
(`Module.compHom` along `Algebra.TensorProduct.includeRight`).

## Auxiliary declarations

* `tmul_one_mul_comm`: for commutative `A`, `(a ⊗ 1) * z = z * (a ⊗ 1)`
  for every `z : A ⊗[k] B`. Proved by induction on `z` over pure tensors
  (`TensorProduct.inductionOn`), using
  `(a ⊗ 1)(a' ⊗ b) = aa' ⊗ b = a'a ⊗ b = (a' ⊗ b)(a ⊗ 1)`
  (`Algebra.TensorProduct.tmul_mul_tmul`).
* `tmulOneEnd a`: the operator `m ↦ (a ⊗ 1) • m` as an element of
  `Module.End (A ⊗[k] B) M`. Its linearity over `A ⊗[k] B` is
  `tmul_one_mul_comm` together with `mul_smul`; `tmulOneEnd_apply` records
  its value.

These hold for any commutative ring `k`.

## Proof of the theorem

1. *Each `a ⊗ 1` acts by a scalar.* Mathlib's Schur lemma
   `IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed`, applied to the
   simple `A ⊗[k] B`-module `M`, says that `algebraMap k (Module.End (A ⊗[k] B) M)`
   is bijective. Surjectivity at `tmulOneEnd a` gives `t : k` with
   `(a ⊗ 1) • m = t • m` for all `m` (`Module.algebraMap_end_apply`).
   Choice gives a function `χ : A → k` with this property for every `a`.
2. *`χ` is a `k`-algebra homomorphism.* `M` is nontrivial
   (`IsSimpleModule.nontrivial`); fix `m₀ ≠ 0`. Over a field
   `s • m₀ = t • m₀` implies `s = t` (`smul_left_injective`), so each
   identity for `χ` is checked by acting on `m₀`:
   * `χ(1) = 1` because `1 ⊗ 1 = 1` (`Algebra.TensorProduct.one_def`);
   * `χ(ab) = χ(a)χ(b)` because `ab ⊗ 1 = (a ⊗ 1)(b ⊗ 1)`, so
     `(ab ⊗ 1) • m₀ = (a ⊗ 1) • χ(b) • m₀ = χ(b) • χ(a) • m₀`, using that the
     scalars of `k` commute with the action of `A ⊗[k] B` (`smul_comm`);
   * `χ(0) = 0` and `χ(a + a') = χ(a) + χ(a')` by `zero_tmul` and `add_tmul`;
   * `χ(algebraMap k A r) = r` because `algebraMap k A r ⊗ 1` is
     `algebraMap k (A ⊗[k] B) r` (`Algebra.TensorProduct.algebraMap_apply`),
     which acts as `r` (`algebraMap_smul`).
3. *Simplicity over `B`.* Let `N` be a `B`-submodule of `M`. It is closed
   under the scalars of `k`, since `algebraMap k B c` acts as
   `includeRight (algebraMap k B c) = algebraMap k (A ⊗[k] B) c`
   (`AlgHom.commutes`), that is, as `c`. It is then closed under the whole
   of `A ⊗[k] B`: by induction over pure tensors,
   `a ⊗ b = (a ⊗ 1)(1 ⊗ b)` acts on `m ∈ N` as `χ(a) • ((1 ⊗ b) • m)`,
   which lies in `N`, and sums are handled by `add_smul`. So `N` has the
   same carrier as an `A ⊗[k] B`-submodule `N'`, and simplicity of `M` over
   `A ⊗[k] B` gives `N' = ⊥` or `N' = ⊤`, hence `N = ⊥` or `N = ⊤`.
   Nontriviality of the lattice of `B`-submodules comes from the
   nontriviality of `M`, so `M` is a simple `B`-module.

## Relation to the source

The statement's source is Etingof et al., *Introduction to Representation
Theory* (Corollaries 2.3.10 and 2.3.12, printed p. 12; Theorem 3.10.2(ii),
printed pp. 56–57), as given in the statement's Markdown. Step 1 is the form
of Schur's lemma of Corollary 2.3.10 applied to the central elements
`a ⊗ 1`; steps 2 and 3 replace the general tensor-product decomposition of
Theorem 3.10.2(ii) by a direct argument for the case where the factor for
`A` is one-dimensional.
