# Vanishing of δ on the open stratum

B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Lemme 5.6.4 (printed p. 101); source
`ngo-2010-fundamental-lemma-published`:

> Supposons que \(\deg(D)>2g\). Alors \(\delta(\psi_G)=0\) où \(\psi_G\) est
> l'élément maximal de \(\Psi\).
>
> Démonstration. — C'est immédiat à partir de 4.9.4.

The hypothesis \(\deg(D)>2g\) enters only through Ngô's §4.7, which provides
points of the base where the cameral curve is smooth. By formula 4.9.4,
\(\delta_a=0\) at such a point, because the cameral curve is then its own
normalization. This file states the remaining step: one point of the pointed
base with a smooth cameral curve forces \(\delta\) to vanish on the greatest
stratum. It does not prove it, and it does not contain the input from §4.7.

## Statement

`DeltaVanishesOnTopStratumStatement` quantifies over the data and hypotheses
of `Langlands.Ngo.Hitchin.DeltaAntitoneOnStrataStatement` (Ngô 5.6.2 and
5.6.5). These are the data of `Langlands.Ngo.Hitchin.DeltaConstantOnStrataStatement`,
with \(U\) = `regularBase X rs a`, \(\Delta\) = `cameralDelta X rs a ρ π hπ P F κ`
and \(\delta(y)\) = `deltaAtPoint U.left Δ (forgetToRegular X rs a π x y)` for
points \(y\) of the pointed base `pointedBase X rs a π x`, together with a
commutative group scheme \(E\) over the pointed base, with smooth structure
morphism, and \(n\in\mathbb N\) such that at every geometric point \(s\) the
abelian rank of the fibre of \(E\) (`Langlands.AbelianScheme.HasChevalleyRanks`)
plus \(\Delta\) at the image of \(s\) is \(n\). It further assumes:

- there are an algebraically closed field \(\Omega\) and a geometric point
  \(s:\operatorname{Spec}\Omega\to\tilde{\mathcal A}\) of the pointed base such
  that the fibre of the cameral curve
  `(cameralCover X π (regularParameter X rs a)).hom ≫ projection X U`
  over `s ≫ forgetToRegular X rs a π x`, that is, the second projection of the
  pullback, is a smooth morphism to \(\operatorname{Spec}\Omega\).

It concludes: for every scheme \(N\) with \(p:N\to U\) carrying a universal
cameral normalization `M` (`M.IsUniversal`), every `RadicialStratification`
\(S\) of `(pointedNormalization X rs a π x p).hom`, and every stratum \(i\)
that is greatest (`IsTop i`) for the order of
`Langlands.Topology.FrontierStratification`, \(\delta(y)=0\) for every point
\(y\) with label \(i\).

## Comparison with the source

- Ngô's lemma is about the stratification of (5.3.3), whose greatest element
  \(\psi_G\) is the open stratum. Here the conclusion is made for every radicial
  stratification of the projection and every greatest stratum; if a
  stratification has no greatest stratum the conclusion is empty. When a
  greatest stratum exists, its closure is the whole pointed base, so it
  contains the image of the given smooth point.
- The hypothesis \(\deg(D)>2g\) is replaced by the existence of a point of the
  pointed base with a smooth cameral curve, which is what Ngô's §4.7 gives under
  that hypothesis. The point has to lie in the pointed base, that is, the mark
  has to land in the regular locus at that point.
- The group scheme \(E\) of 5.6.2 is among the hypotheses, so that the
  statement follows from 5.6.2: the given point has \(\delta=0\), and \(\delta\)
  is antitone on the strata. Ngô's one-line proof suggests a different route:
  the points with a smooth cameral curve form an open set, which meets the
  dense open greatest stratum, and \(\delta\) is constant there by 5.6.1. That
  route does not need \(E\), but it needs the openness of the smooth locus of
  the cameral family.
- The smoothness hypothesis concerns the cameral curve itself, as in Ngô. The
  invariant `cameralDelta` is computed on the split cameral curve, which is
  étale over the cameral curve. So the split curve is smooth over \(\Omega\)
  at that point, hence normal, and it is its own normalization.
