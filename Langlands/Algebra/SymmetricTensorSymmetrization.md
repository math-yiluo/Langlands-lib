# Symmetric tensors embed in the symmetric algebra

Let $R$ be a field of characteristic zero and $M$ an $R$-module. This module
proves that the canonical projection
$\mathrm{Tens}(M)\to\mathrm{Sym}(M)$ (Mathlib's `SymmetricAlgebra.algHom`)
is injective on the span of the tensor powers $x\otimes\cdots\otimes x$,
$x\in M$, including $1$. The Library calls this span `symmetricTensors M`,
which is defined in `Langlands.Stabilization.Local.Archimedean.HarishChandraMap`.

## Declarations

- `tensorSymmetrization R M : Sym(M) →ₗ[R] Tens(M)` is the normalized
  symmetrization. It is built from the Library's symmetrization
  `Langlands.Algebra.UniversalEnveloping.symmetricAlgebraSymmetrize` for the
  Lie algebra $\mathrm{Tens}(M)$ with the commutator bracket. The composite
  first maps $\mathrm{Sym}(M)$ to $\mathrm{Sym}(\mathrm{Tens}(M))$ by
  functoriality, then symmetrizes into $U(\mathrm{Tens}(M))$, and then
  applies the algebra map $U(\mathrm{Tens}(M))\to\mathrm{Tens}(M)$ induced by
  the identity. On a monomial $x_1\cdots x_d$ it gives
  $(d!)^{-1}\sum_\pi x_{\pi1}\otimes\cdots\otimes x_{\pi d}$. The module
  proves this formula only for powers.
- `symmetricWord_replicate`: in the enveloping algebra of any Lie algebra, the
  symmetrized word whose letters all equal $y$ is $y^d$.
- `tensorSymmetrization_ι_pow`: the symmetrization sends $x^d\in\mathrm{Sym}(M)$
  to $x^{\otimes d}$.
- `tensorSymmetrization_algHom_of_mem`: on the span of the tensor powers,
  symmetrization undoes the projection.
- `algHom_injOn`: the projection is injective on that span.

## Proofs

For `symmetricWord_replicate`, every reordering of a constant word is the
same word. The average over the $d!$ permutations is therefore the ordered
word $y\cdots y=y^d$; the factor $d!$ is invertible since $R$ has
characteristic zero.

For `tensorSymmetrization_ι_pow`, write $x^d$ as the product of the list
consisting of $d$ copies of $x$. `symmetricAlgebraSymmetrize_prod` turns its
symmetrization into a symmetrized word, `symmetricWord_replicate` evaluates
it, and the induced map $U(\mathrm{Tens}(M))\to\mathrm{Tens}(M)$ sends the
resulting power of the generator to $x^{\otimes d}$.

For `tensorSymmetrization_algHom_of_mem`, both sides are linear in $s$. On a
generator $x^{\otimes d}$ the projection gives $x^d$, and the previous lemma
sends this back to $x^{\otimes d}$. Span induction concludes.

For `algHom_injOn`, two elements of the span with the same projection are
equal, since applying `tensorSymmetrization` to both projections recovers
each of them.
