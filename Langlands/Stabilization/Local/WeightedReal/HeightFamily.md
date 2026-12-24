# The exponential family of the real heights

J. Arthur, *An introduction to the trace formula*, in *Harmonic Analysis, the
Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4 (2005), §18, p. 102,
attaches to
a point \(x\) of \(G(F_v)\) the points \(H_P(x)\in\mathfrak a_M\),
\(P\in\mathcal P(M)\). The points \(Y_P=-H_P(x)\) form a positive
\((G,M)\)-orthogonal set, so the functions
\(v_P(\lambda,x)=e^{-\lambda(H_P(x))}\), \(\lambda\in i\mathfrak a_M^*\), form a
\((G,M)\)-family (18.1). Its value at zero
\(v_M(x)=\lim_{\lambda\to0}\sum_P v_P(\lambda,x)\theta_P(\lambda)^{-1}\) (18.2)
is the volume of the convex hull in \(\mathfrak a_M^G\) of the projections of
the points \(-H_P(x)\). For a Levi subgroup \(L\supseteq M\), the
\((G,L)\)-family \(v_Q(\lambda,x)=v_P(\lambda,x)\), for \(P\in\mathcal P(M)\)
with \(P\subseteq Q\) and \(\lambda\in i\mathfrak a_L^*\), is the one induced
from \(\{v_P\}\) as in §17, p. 99. Since \(H_Q(x)\) is the projection of
\(H_P(x)\) onto \(\mathfrak a_L\), it is the exponential family of the points
\(H_Q(x)\), and its value at zero is the weight \(v_L(x)\).

The module `HeightFamily` states this for the real coordinates
`X : RealJData D R a` of the module `OrbitalIntegral`. There, the weight
`X.weight L g` of a Levi space `L` is defined directly as a hull volume, from
the heights of the initial coordinates `X.A` when `L = a`, and from those of
the coordinates `(X.larger L).A` of the larger Levi subgroup otherwise.
`RealJData` does not relate the two kinds of heights. The statement therefore
assumes the projection identity \(H_Q(g)=H_P(g)_L\) explicitly.

## Definitions

- `RealJData.chamberHeight X g S : a`: for a chamber `S ∈ parabolics R a`,
  the height `X.A.height ⟨S, _⟩ g ∈ relativeSpace R a`
  (\(\mathfrak a_M^G\)), included in `a`. It is `0` for a set of roots that is
  not a chamber.
- `RealJData.heightFamilyAt X g`: the family
  `heightFamily a (X.chamberHeight g)`, that is
  \(v_P(i\Lambda,g)=\exp(-i\Lambda(H_P(g)))\) for \(\Lambda\in\mathfrak a_M^*\).
- `RealJData.IsHeightCompatible X`: for every `L : leviSpaces R a` with
  `L.val ≠ a`, every chamber `Q ∈ parabolics R L.val`, every chamber
  `S ∈ parabolics R a` with `Q ⊆ S`, and every `g`, the height
  `(X.larger L).A.height Q g` is, as a vector of `E`, the orthogonal projection
  `L.val.starProjection` of `X.A.height S g`. Here `Q ⊆ S` as sets of positive
  roots means \(P\subseteq Q\) as parabolic subgroups, for the parabolic \(P\)
  of `S`.

## Statement

`HeightFamilyStatement X` says: if `X.IsHeightCompatible`, then for every
`g : rationalPoints G`,

1. `IsFamily R a (X.heightFamilyAt g)`: the family consists of smooth
   functions on \(\mathfrak a_M^*\), and it is a \((G,M)\)-family;
2. for every `L : leviSpaces R a`,
   `familyZeroValue R L.val (inducedFamily R L.val a (X.heightFamilyAt g))`
   equals `(X.weight L g : ℂ)`.

Here `inducedFamily R L.val a c` evaluates `c` at a chosen chamber `S` of `a`
with `Q ⊆ S`, on the extension of \(\Lambda\in\mathfrak a_L^*\) to
\(\mathfrak a_M\) by the orthogonal projection, and `familyZeroValue` is the
limit at `0` of the sum \(\sum_Q c_Q(i\Lambda)\theta_Q(i\Lambda)^{-1}\) along the
parameters where no \(\theta_Q\) vanishes. For `L = a` the statement uses no
compatibility hypothesis, and the weight is Arthur's volume of the hull of the
points `-X.A.height S g`.

This file states the result and does not prove it.

## Lean notes

All typeclass hypotheses of `HeightFamilyStatement` are binders of its own
signature, as `#check @HeightFamilyStatement` in the file displays:
`[IsAffine G.X.left]`, `[LocallyOfFiniteType G.X.hom]`, `[IsAffine M.X.left]`,
the finite-dimensional inner product space `E`, and `[MeasurableSpace E]`,
`[BorelSpace E]` for the Haar measures on the spaces `relativeSpace R L`
in `RealJData.weight`.
