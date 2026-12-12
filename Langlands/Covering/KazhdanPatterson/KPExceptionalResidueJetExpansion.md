# Expanding an exceptional residue in derivatives of a regularized family

`kpExceptionalResidueJetExpansion` proves `KPExceptionalResidueJetExpansion` for the cover `D`
with parameter `c`. This is a local consequence of the normalization of the exceptional
residue in Kazhdan and Patterson, *Metaplectic forms*, §II.1, pp. 113–114, in the coordinates
and Tate normalization of `IsKPExceptionalResidue`. It isolates the analytic step needed to
apply a constant term criterion for finite sums of derivatives to a residue on a restricted
space of sections.

## Statement

Fix an exceptional character with real exponent, root characters and completed L-functions as
in `KPExceptionalResidueStatement`. Let `S` be any set of functions on the cover, let `U` be
open and dense in `ℂʳ`, and let `θ` be a residue of `Eis` on `S` relative to `U`. Fix `f ∈ S`.
The normalized family at `f` is

\[
 \Phi(\nu,g)=\left(\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j))\right)^{-1}Eis(\nu,f,g).
\]

Let `T` consist of the points of `U` at which all the factors are analytic at the indicated
arguments. Assume `IsLocallyUniformHolomorphicAt Φ T 0` for a topology on the cover. In
particular, `Φ` on `T` agrees near zero with a family `H` pointwise holomorphic on a common
neighbourhood. Only this part of the hypothesis is used.

Let `d` be a scalar function and `G` a family on the cover, holomorphic in `ν` pointwise on
a neighbourhood `W` of zero in the sense of `DifferentiableOn ℂ`. Suppose `d` is nonzero
arbitrarily close to zero and `d ν · Eis ν f = G ν` on `W ∩ U`. Then for some direction `e`,
some natural number `N` and some complex coefficients `b i`,

\[
 \theta(f)(g)=\sum_{i<N} b_i\left.\frac{d^i}{dt^i}G(t e,g)\right|_{t=0}
\]

for every `g`. The direction and coefficients work simultaneously for all `g`.

## Proof

The regular arguments form a dense set by `dense_setOf_forall_analyticAt_affine` and openness
and density of `U`. Uniqueness of limits along `T` gives `θ f = H 0`. The exceptional character
supplies the analytic germ `C` of the reciprocal product by
`IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor`. On a small open
neighbourhood `B` of zero, `C · G = d · H` holds first on `B ∩ T` by the two defining
identities, then on `B` by continuity.

Apply `exists_lineJet_division` with both of its families equal to `G`. Its implication between
vanishing sums of jets is the identity implication, and the preceding equality supplies the
divisibility assumption. This gives another holomorphic family `H'` satisfying `d · H' = C · G`
near zero and an expansion of `H' 0` in jets. Where `d` is nonzero the two families agree.
Such points occur in every neighbourhood of zero, so continuity gives `H 0 = H' 0` and the
claimed expansion.
