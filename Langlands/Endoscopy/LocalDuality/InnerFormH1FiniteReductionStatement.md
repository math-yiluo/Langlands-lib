# Borel–Serre for inner forms from the torus normalizer: the reduction

`Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteReductionStatement : Prop`
is the implication

`InnerFormTorusNormalizerStatement → InnerFormH1FiniteStatement`.

`InnerFormTorusNormalizerStatement` provides, for the twisted Galois action
`σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` on `G(K)` over any field `F` of characteristic `0`,
the subgroups of Serre's proof of the theorem of Borel–Serre (J.-P. Serre,
*Galois cohomology*, Springer 1997, III §4.3, Theorem 4): the `K`-points `T`
of a maximal torus of the inner form, its normalizer `N`, its centralizer `C`
in the identity component and the unipotent part `U` of `C`, together with
Hilbert's Theorem 90 for `T` over a splitting field and Springer's lemma (every
cocycle is cohomologous to an `N`-valued one).
`InnerFormH1FiniteStatement` is the finiteness of the set of classes of
locally constant `1`-cocycles for that action when `F` is a nonarchimedean
local field of characteristic `0` or is isomorphic to `ℝ` or `ℂ`.

The implication is the group-theoretic and arithmetic half of Serre's proof:
property (F) of the Galois group of a local field, finiteness of `H¹` with
finite coefficients, the dévissage of nonabelian `H¹` along normal subgroups
(I §5.5), triviality of `H¹` with uniquely divisible nilpotent coefficients,
and the torus case. The statement does not prove it.
