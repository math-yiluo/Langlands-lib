# A commutative tensor factor acts by a character

`Langlands.LinearAlgebra.SimpleTensorModuleCharacterStatement` takes an
algebraically closed field `k`, a commutative `k`-algebra `A`, and a
`k`-algebra `B`. Let `M` be a simple left `A ⊗[k] B`-module of finite
dimension over `k`, with scalar action compatible with the tensor
product algebra. The algebras can have arbitrary dimension, and the field,
the algebras and the module have independent Lean universes.

The first conclusion is a `k`-algebra character `χ : A →ₐ[k] k` such
that `(a ⊗ 1) • m = χ(a) • m` for every `a : A` and `m : M`.
The second is simplicity of `M` over `B` with the restricted action via
`Algebra.TensorProduct.includeRight`, which sends `b` to `1 ⊗ b`.

The mathematical origin is Schur's lemma applied to the central operators
`a ⊗ 1`. Their scalar action gives the character and makes each
`B`-submodule stable under the full tensor-product algebra. In the
tensor-product decomposition of a finite-dimensional simple module, this
is the case where the simple factor for `A` is one-dimensional.

## Source

P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and
E. Yudovina, *Introduction to Representation Theory*, Student Mathematical
Library 59, AMS, 2011. Corollaries 2.3.10 and 2.3.12, printed p. 12, give
Schur's lemma over an algebraically closed field and the
one-dimensionality of finite-dimensional simple modules over a commutative
algebra. Theorem 3.10.2(ii), printed pp. 56–57, gives the decomposition
over a tensor product. Source `etingof-et-al-introduction-representation-theory`,
SHA-256 `6ecd809a32ec277a72785868ad1adc9e4cd2ee7d361a9a84fa40af34f56464cf`.
[Author-hosted text](https://math.mit.edu/~etingof/representationtheorybook.pdf)
