# The trace of the idempotent of a split cyclic module

Let `A` be an algebra over a field `k`. For a vector `u` of an `A`-module
`P`, an `A`-linear section `s : P → A` of the cyclic map `a ↦ a • u`
satisfies `s(x) • u = x`. Then `e = s(u)` is an idempotent of `A`. For a
finite-dimensional target `N`, `SplitCyclicModuleTraceStatement` gives the
finite-dimensionality of `Hom_A(P, N)` and the equality of the trace of
`e ∘ γ` on `N` with the trace of postcomposition by `γ` on `Hom_A(P, N)`
for each `A`-linear endomorphism `γ` of `N`.

`splitCyclicModuleTrace` uses evaluation `E(f) = f(u)` and the map
`L(y)(x) = s(x) • y`. The section identity and `A`-linearity give
`L E = 1`, which embeds the space of homomorphisms in `N`. The composite
`E L` is the action of `e`. The identity `tr(E L γ) = tr(L γ E)` follows
from cyclicity of trace between finite-dimensional spaces. The second
composite acts by postcomposition with `γ`.

For a simple module over a semisimple ring, `exists_section_of_simple`
splits the surjective cyclic map at any nonzero vector. Taking `N = P`
and `γ = 1` shows that `e` has trace equal to the dimension of
`End_A(P)`. The trace is one when that endomorphism space is the scalar
field. If `P` and `N` are inequivalent simple modules, `L(y)` vanishes
by Schur's lemma, so evaluation gives `e • y = 0`.

This split cyclic module proof gives the algebraic trace comparison used
when the finite Hecke image supplies a rank-one projector. The isolating
operator and the trace comparison appear in R. Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §1, p. 655 and §5, p. 661.
