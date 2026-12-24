# Normalizer representatives of cell targets and their transfer between fields

The module states two statements about realizations of cell targets
(`CellTarget.Realizes`, module `FacetNormalizerCells`) by elements of the
normalizer of a maximal split torus. Together they imply
`Facet.PairedRealizationStatement` (module `FacetCellCovering`). They follow
the proof of Lemma 3.11 and §§3.8–3.9 of Waldspurger, *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées*, Ann. Inst.
Fourier 59 (2009), pp. 1772–1775. The module defines one predicate, states
the two statements and does not prove them.

- `Facet.Chart.NormalizesSplitTorus`: a rational point normalizes the
  rational points of a maximal split torus lying in the chart torus;
- `Facet.NormalizerRealizationStatement` (one field): every realization of
  a cell target is carried, by a point \(lb\) of the parabolic, to the
  target of a realization by such a normalizer element;
- `Facet.NormalizerTransferStatement` (two fields): a cell target realized
  in \(F\) by such a normalizer element is realized, with the same target
  and grade maps, by such an element of \(G(F')\).

## The predicate

Let `C : Chart R P` be a chart over a nonarchimedean local field \(F\) and
let \(g\in G(F)\), where \(G\) is `C.G`. `C.NormalizesSplitTorus g` asks
for an affine commutative group scheme \(T\) over \(F\) and a homomorphism
`a : T.toGrp ⟶ C.G` such that

- `IsMaximalSplitTorus a`: \(a\) is a maximal split torus of \(G\);
- every geometric point \(s\) of \(T\) over the separable closure of \(F\)
  maps to a point `C.point b` of the chart torus (`Chart.point`, module
  `FacetChart`: the pinned torus conjugated by the chart element `C.g`);
- \(g\) lies in the normalizer, in \(G(F)\), of the image of \(T(F)\)
  under \(a\).

The first two conditions are those on the split torus in `Chart.Special`
(module `FacetBase`). The predicate asks nothing about integrality; in the
statements below the realizations provide it.

## The statements

Both statements have hypotheses of `Facet.CellCoveringStatement` and
`Facet.PairedRealizationStatement` (module `FacetCellCovering`): the good
characteristic bound `WaldspurgerGood N (ringChar k)` with
\(\operatorname{rank} X\le N\), invariant Euclidean frames, the position
conditions for \(v_0\) and \(v\) in both transports, inherited
realizations `Y`, `Y₀`, a full fixer `U` of \(v\) and an inclusion
`i : U.Inclusion U₀`.

`Facet.NormalizerRealizationStatement` concerns one field and also takes
a parabolic `J : Y.Parabolic T q`. Let \(n\in G(F)\) realize a cell target
\(c\) through `i`. Then there are a cell target \(c'\) and a realization
\(m\in G(F)\) of \(c'\) through `i` with `Y.C.NormalizesSplitTorus m`,
together with a Levi point \(l\) and a radical point \(b\) of `J` such
that \(lb\) carries the target of \(c\) to the target of \(c'\)
(`Chart.Carries`). The grade maps of \(c'\) may differ from those of
\(c\). By `Inherited.Parabolic.cell_eq_iff` (module `FacetCellCovering`)
the carrying condition says that \(n\) and \(m\) have the same cell
\(Q(F)\,n\,G_v\).

`Facet.NormalizerTransferStatement` concerns two fields \(F\), \(F'\) with
the same residue field \(k\), the same root sets and the same residual
action `Z`. It takes inherited realizations `Y`, `Y₀` over \(F\) and `Y'`,
`Y₀'` over \(F'\), full fixers `U`, `U'` and inclusions
`i : U.Inclusion U₀`, `i' : U'.Inclusion U₀'`, and no parabolic. If
\(m\in G(F)\) realizes a cell target \(c\) through `i` and
`Y.C.NormalizesSplitTorus m` holds, then some \(m'\in G(F')\) realizes the
same cell target \(c\) through `i'`, and `Y'.C.NormalizesSplitTorus m'`
holds. With the universes of the two fields exchanged, the same statement
gives the transfer from \(F'\) to \(F\).

## Relation to the source

In Waldspurger's notation (§3.8, p. 1772), \(T_{d,F}\) is the maximal
\(F\)-split subtorus of \(T_d\), \(N_{d,F}\) is its normalizer in
\(G_d=G(F)\), and \(V^d\) is the apartment of \(T_{d,F}\).
`Chart.NormalizesSplitTorus` says that \(g\) lies in \(N_{d,F}\) for a
maximal split torus in the chart torus. Realizations of cell targets are
integral points, as are the representatives \(\mu_F\in K_d\) of
Lemma 3.11.

- `Facet.NormalizerRealizationStatement` is the classical bijection quoted
  in the proof of Lemma 3.11 (p. 1775): the map
  \(n\mapsto Q_d\,n\,G_{d,v}\) on \(N_{d,F}\) induces a bijection of
  \(N^L_{d,F}\backslash N_{d,F}/(N_{d,F}\cap G_{d,v})\) with
  \(Q_d\backslash G_d/G_{d,v}\). In particular every double coset
  \(Q_d\,g\,G_{d,v}\) meets \(N_{d,F}\). By Lemma 3.11 it contains
  \(\mu_F\) for some \(\mu\) in the set \(M\subset N^{d,0}_{\mathrm{red},v_d}\),
  and \(\mu_F\in K_d\) (p. 1775). The element \(\mu_F\) moves \(v\) to
  \(\mu_R(v)\) and induces the map \(\operatorname{Ad}\circ\pi_N(\mu)\) of
  reductive quotients (diagram 3.9(4), p. 1774). These data form the cell
  target \(c'\).
- `Facet.NormalizerTransferStatement` is the comparison of fields through
  \(n\mapsto n_F\). By Proposition 3.8 (pp. 1772–1773) the inclusion of
  \(N_d\) induces a bijection \(N_d/T_{d,+}\to N_{d,F}/R_{d,c,+}\), where
  \(R_{d,c,+}\) acts trivially on \(V^d\). So by §3.9 (p. 1773) an element
  of \(N_{d,F}\) is \(\mu_F\,r\) with \(\mu\in N^d_{\mathrm{red}}\) and
  \(r\in R_{d,c,+}\). The map \(n\mapsto n_F\) is compatible with the
  actions on the apartment; \(\mu\in N^d_{\mathrm{red},v}\) exactly when
  \(\mu_F\in G_{d,v}\), and \(\mu\in N^d_{\mathrm{red},v_d}\) exactly when
  \(\mu_F\in K_d\). Diagram 3.9(4) gives maps of reductive quotients that
  depend on \(\mu\) only, not on the field. The element \(\mu_{F'}\) of
  \(N_{d,F'}\) therefore has the same target and the same grade maps as
  \(\mu_F\). The factor \(r\) fixes \(V^d\). It lies in
  \(R_{d,c,+}\), the largest normal pro-\(p\) subgroup of the fixer
  \(R_{d,c}\) (§3.3, p. 1768), and the argument also uses that \(r\) has
  trivial image in the reductive quotients, which the source does not
  state. Then \(\mu_F\,r\) and \(\mu_F\) have the same target and grade
  maps.

## The reduction to these statements

The two statements give `Facet.PairedRealizationStatement`. Let
\(n\in G(F)\) realize \(c\) through `i`.
`Facet.NormalizerRealizationStatement` for \(F\) and the parabolic `J`
gives \(c'\), a normalizer realization \(m\in G(F)\) of \(c'\) and the
carrying point \(lb\). `Facet.NormalizerTransferStatement` from \(F\) to
\(F'\), applied to \(m\), gives a realization \(m'\in G(F')\) of \(c'\)
through `i'`. This is the first part of `Facet.PairedRealizationStatement`.
The second part exchanges the fields: the realization statement for \(F'\)
and `J'`, then the transfer statement from \(F'\) to \(F\). The reduction
uses the realization statement in the universes of both fields and the
transfer statement in both directions. This file does not contain the
reduction.
