# Normalizer representatives of cell targets and their transfer between fields

The module states two statements about realizations of cell targets
(`CellTarget.Realizes`, module `FacetNormalizerCells`) by elements of the
normalizer of a maximal split torus. Together they imply
`Facet.PairedRealizationStatement` (module `FacetCellCovering`). They are
motivated by Lemma 3.11, §§3.8–3.9 and the Lie algebra comparisons in
§§5.2–5.3 and 6.9 of Waldspurger, *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées*, Ann. Inst.
Fourier 59 (2009). The module defines one predicate, states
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

Waldspurger's \(G_d\) is an inner form of \(G\). The isomorphism
\(\xi_d:G_d\to G\) is defined over \(F^{\mathrm{nr}}\) (§3.3,
pp. 1767–1768). In §3.8 (p. 1772), \(T_{d,F}\) is the maximal
\(F\)-split subtorus of \(T_d\), \(N_{d,F}\) is its normalizer in
\(G_d\), and \(V^d\) is its apartment. `Chart.NormalizesSplitTorus`
expresses the corresponding normalizer condition on rational points.
The inclusion of charts in the statements models the role of a Levi
\(L_d\) inside \(G_d\) in §5.3 (pp. 1787–1788). The hypotheses allow
general chart inclusions satisfying `Inherited.At.Inclusion`.

- `Facet.NormalizerRealizationStatement` uses the existence part of the
  classical bijection quoted in the proof of Lemma 3.11 (p. 1775). The map
  \(n\mapsto Q_d\,n\,G_{d,v}\) on \(N_{d,F}\) induces a bijection of
  \(N^L_{d,F}\backslash N_{d,F}/(N_{d,F}\cap G_{d,v})\) with
  \(Q_d\backslash G_d/G_{d,v}\). In particular every double coset
  \(Q_d\,g\,G_{d,v}\) meets \(N_{d,F}\). By Lemma 3.11 it contains
  \(\mu_F\) for some \(\mu\) in the set \(M\subset N^{d,0}_{\mathrm{red},v_d}\),
  and \(\mu_F\in K_d\) (§3.10, p. 1775). The element \(\mu_F\) moves \(v\)
  to \(\mu_R(v)\). The chart statement also asks for the Lie grade maps of
  this move in both charts, as part of realizing \(c'\).
- `Facet.NormalizerTransferStatement` models the comparison of fields through
  \(n\mapsto n_F\). By Proposition 3.8 (pp. 1772–1773) the inclusion of
  \(N_d\) induces a bijection \(N_d/T_{d,+}\to N_{d,F}/R_{d,c,+}\), where
  \(R_{d,c,+}\) acts trivially on \(V^d\). So by §3.9 (p. 1773) an element
  of \(N_{d,F}\) is \(\mu_F\,r\) with \(\mu\in N^d_{\mathrm{red}}\) and
  \(r\in R_{d,c,+}\). The map \(n\mapsto n_F\) is compatible with the
  actions on the apartment. For \(v\in V^d_{(p)}\),
  \(\mu\in N^d_{\mathrm{red},v}\) exactly when
  \(\mu_F\in G_{d,v}\), and \(\mu\in N^d_{\mathrm{red},v_d}\) exactly when
  \(\mu_F\in K_d\). This suggests choosing the lift \(\mu_{F'}\) for
  the second field.

Diagram 3.9(4) (p. 1774) describes conjugation on the **group** fixers and
their reductive quotients. The maps in a `CellTarget` act on **Lie algebra**
grades. For \((v,s)\in V^d_{(p)}\times\mathbb Z_{(p)}\), §5.2 (p. 1785)
defines the Lie reduction \(\pi_{d,v,s}\) with kernel the strict-depth
lattice. In the proof of §5.3(4) (p. 1788), Waldspurger uses both the
group diagram and a separate diagram comparing the Levi Lie reductions
\(\pi^L_{d,v,s}\) and \(\pi^L_{d,\mu_R(v),s}\) under the action of
\(\mu_F\). Section 6.9 (p. 1805) also invokes a Lie analogue of 3.9(4).

The chart formulation requires a common action in both charts at **every**
rational depth and at the positions allowed by the statements. The group
diagram alone cannot give these comparisons. Moreover, the transfer starts
with an arbitrary normalizer realization. To use the lift \(\mu_{F'}\) for
\(\mu_F r\), one must also control \(r\in R_{d,c,+}\) (§3.3, pp. 1768–1769).
It fixes the apartment because it lies in \(R_{d,c}\) (§3.8), but this
argument would also require its action on the relevant Lie grades to be
trivial. These extra requirements are part of the derived problem.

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
