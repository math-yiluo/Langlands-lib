# Ordinary tempered-character density for compact-centre real Lie groups

`Langlands.Archimedean.HarishChandraTemperedCharacterDensityStatement`
expresses Bouaziz's Corollary 3.3.2(c) with the invariant open set equal to the
whole group and with compact centre. For such a group in the
Harish-Chandra class, each maximal compact subgroup \(K\), and each left Haar
measure \(\mu\), every conjugation-invariant distribution lies in the
pointwise closure of the complex span of the irreducible tempered characters.
Maximality of \(K\) is expressed by inclusion among compact subgroups. The
group, model space and chart space have independent universes. Bouaziz
attributes the density result to Arthur's Theorem 1.1.1.
[Bouaziz (1994), Corollary 3.3.2(c), p. 582](https://www.numdam.org/item/10.24033/asens.1701.pdf)

## Distributions and weak closure

The tests are complex-valued smooth functions with compact support on \(G\).
`IsConjugationInvariantDistribution` requires the chartwise continuity
estimates of `ManifoldTestFunction.IsDistribution` and invariance under the
pullback by \(x\mapsto gxg^{-1}\) for every \(g\in G\). The ambient function
space on these tests has the product topology. Thus closure of the span means
that a finite linear combination of tempered characters can approximate the
values of the distribution on any given finite collection of tests to any
positive tolerance. On the distributions this is the weak topology given by
evaluation on tests.

## The character generators

`IrreducibleUnitaryHilbertRepresentation` records a jointly continuous unitary
action on a complex Hilbert space, with topological irreducibility and
admissibility on \(K\). Its `finitePart` is the subspace of vectors whose
actual \(K\)-orbits span finite-dimensional spaces. `IsDifferentiatedAction`
requires these vectors to be smooth and gives them an action of the
complexified tangent Lie algebra. The action on a real tangent vector agrees
with the Hilbert-space derivative along every differentiable curve through
the identity with that tangent vector. In particular this describes the
action on real one-parameter subgroups. The action is equivariant under
the compact action and the complexification of tangent conjugation by \(K\).

`IsTempered` requires the matrix coefficients of pairs of finite vectors to be
in \(L^p(G,\mu)\) for every finite real \(p>2\), the compact-centre
temperedness criterion. The universe-zero requirement in `IsTemperedCharacter`
uses the separability of irreducible continuous Hilbert representations of a
second-countable group. The orbit of a nonzero vector is separable, its closed
linear span is invariant, and irreducibility makes the span dense. A finite
or countable Hilbert basis then gives a model in universe zero.

`integratedAction_apply` specifies the bounded operator on vectors by the
Bochner integral

\[
  \pi(f)v=\int_G f(g)\pi(g)v\,d\mu(g).
\]

`IsTemperedCharacter` requires this operator to be trace class for every
test and the distribution value to be its `operatorTrace`. A positive
rescaling of Haar measure preserves the \(L^p\) property and rescales all
the integrated actions and their traces by the same scalar, which leaves the
character span independent of the chosen normalization.
