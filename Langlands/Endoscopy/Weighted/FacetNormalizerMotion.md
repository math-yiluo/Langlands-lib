# Paired motion of torus normalizers in two fields

The module states `Facet.NormalizerPairedMotionStatement`, a comparison of
two fields at the level of charts. It proves that this statement implies
`Facet.NormalizerTransferStatement` (module `FacetNormalizerTransfer`). The
statement is a chart formulation, derived from §§3.8–3.9 of Waldspurger,
*Endoscopie et changement de caractéristique : intégrales orbitales
pondérées*, Ann. Inst. Fourier 59 (2009), pp. 1772–1774, and from the Lie
algebra compatibility used in §5.3 (p. 1788) and §6.9 (p. 1805). The module
states it and does not prove it.

The reduction uses `Facet.Chart.Carries.smul_mem_lattice_iff` from
[FacetCarryingLattices](FacetCarryingLattices.md). An element carrying
  \(v\) to \(w\) maps the coordinate lattice of depth \(d\) at \(v\) onto
  the one at \(w\).

The other ingredients are as follows.

- `Facet.NormalizerPairedMotionStatement` (stated, not proved);
- `Facet.Chart.GradedMotion.of_partner` (proved): a graded motion passes to
  a partner element that carries the same points and acts in the same way on
  leading terms;
- `Facet.normalizerTransfer_of_pairedMotion` (proved): the reduction.

## The statement

The hypotheses are those of the chart-level two-field statements such as
`Facet.FacetMotionStatement` (module `FacetMotion`): the good characteristic
bound `WaldspurgerGood N (ringChar k)` with \(\operatorname{rank} X\le N\),
and two nonarchimedean local fields \(F\), \(F'\) with frames over the same
finite field \(k\). In each field there are two charts:

- over \(F\), `C : Chart R P` and `C₀ : Chart R₀ P`, with
  `C₀.Restricts C h j` for `h : R ⊆ R₀` and `j : C.G ⟶ C₀.G`;
- over \(F'\), `E : Chart R P'` and `E₀ : Chart R₀ P'`, with
  `E₀.Restricts E h j'`.

The charts `C`, `E` realize a transport `t : Transport R k`, the charts
`C₀`, `E₀` realize `t₀ : Transport R₀ k`, and `t₀.Restricts t h` holds. All
four charts are normalized by the same words `W` (`Chart.NormalizedBy`), and
all four satisfy `Chart.MaxApartment`: the chart torus contains a maximal
split torus over the ground field. Fix coordinates `f`, `f₀`, `b`, `b₀` of
`C`, `C₀`, `E`, `E₀` (`Chart.Coordinates`).

Let \(m\in G(F)\), where \(G\) is `C.G`, with `C.NormalizesSplitTorus m`.
The statement gives \(m'\in G'(F')\), where \(G'\) is `E.G`, with
`E.NormalizesSplitTorus m'` and four properties. Write \(j(m)\) and
\(j'(m')\) for the images under `rationalPoints.map`.

1. For positions \(v\), \(w\) of `t`, if \(m\) carries \(v\) to \(w\) in
   `C` (`Chart.Carries`), then \(m'\) carries \(v\) to \(w\) in `E`.
2. For points \(v\), \(w\) that are positions of both `t` and `t₀`, if
   \(j(m)\) carries \(v\) to \(w\) in `C₀`, then \(j'(m')\) carries \(v\)
   to \(w\) in `E₀`.
3. For positions \(v\), \(w\) of `t` such that \(m\) carries \(v\) to \(w\)
   in `C`, and every depth \(d\): if \(X\) lies in the lattice of `f` at
   \(v\) and depth \(d\), \(Y\) lies in the lattice of `b` at \(v\) and depth
   \(d\), and \(X\), \(Y\) have the same leading term
   (`Chart.Coordinates.leading`), then \(m\cdot X\) and \(m'\cdot Y\) have
   the same leading term at \(w\) and depth \(d\). The statement assumes
   that \(m\cdot X\) and \(m'\cdot Y\) lie in the lattices at \(w\); by
   `Chart.Carries.smul_mem_lattice_iff` this follows from the carrying
   conditions.
4. The analogue of 3 for `f₀`, `b₀`, \(j(m)\), \(j'(m')\), at points that
   are positions of both transports, when \(j(m)\) carries \(v\) to \(w\)
   in `C₀`.

The properties concern positions only, and the leading terms only when
\(m\) carries the first point to the second. Leading terms are the
reductions of the coordinates, valued in the common space `Residues R k`
of the two fields.

## Relation to the source

In Waldspurger's notation, \(G_d\) is the connected reductive group over
\(F\) of §3.3 (pp. 1767–1768). It comes with an isomorphism
\(\xi_d : G_d\to G\) defined over the maximal unramified extension
\(F^{\mathrm{nr}}\), so in general \(G_d\) is an inner form of \(G\). In
§3.8 (p. 1772), \(T_{d,F}\) is the maximal \(F\)-split subtorus of the torus
\(T_d\), \(N_{d,F}\) is its normalizer in \(G_d\), and \(V^d\) is the
apartment of \(T_{d,F}\). `Chart.NormalizesSplitTorus m` is the chart
analogue: \(m\) normalizes a maximal split torus contained in the chart
torus.

By Proposition 3.8 (pp. 1772–1773) the inclusion of \(N_d\) induces a
bijection \(N_d/T_{d,+}\to N_{d,F}/R_{d,c,+}\), where the group
\(R_{d,c,+}\) acts trivially on \(V^d\). In §3.9 (p. 1773) Waldspurger fixes
a map \(n\mapsto n_F\) from \(N^d_{\mathrm{red}}\) to \(N_{d,F}\) that lifts
the resulting isomorphism \(N^d_{\mathrm{red}}\to N_{d,F}/R_{d,c,+}\). An
element of \(N_{d,F}\) is therefore \(\mu_F\,r\) with
\(\mu\in N^d_{\mathrm{red}}\) and \(r\in R_{d,c,+}\). The element \(m'\) of
the statement corresponds to \(\mu_{F'}\). The source gives the following
compatibilities of \(n\mapsto n_F\). None of them depends on the field.

- The map is compatible with the actions on \(V^d\) (§3.9, p. 1773). This
  gives properties 1 and 2.
- Diagram 3.9(4) (p. 1774) concerns groups. For \(v\in V^d_{(p)}\) and
  \(v'=n_R(v)\), \(\mathrm{Ad}(n_F)\) maps \(G_{d,v}\) onto \(G_{d,v'}\) and
  induces \(\mathrm{Ad}\circ\pi_N(n)\) on the reductive quotients
  \(\bar G_{d,v}\to\bar G_{d,v'}\).
- Properties 3 and 4 concern Lie algebras, and come from a Lie analogue of
  diagram 3.9(4). The Moy–Prasad lattices \(\mathfrak g_{d,v,r}\) and their
  reductions \(\pi_{d,v,r}\), for \((v,r)\in V^d_{(p)}\times\mathbb Z_{(p)}\),
  are those of §5.2 (p. 1785). In §5.3 (p. 1788) Waldspurger uses diagram
  3.9(4) together with "a similar diagram" relating the maps
  \(\pi^L_{d,v,r}\) and \(\pi^L_{d,v',r}\). In §6.9 (p. 1805) he uses
  diagram 3.9(4) together with "an analogous diagram for the Lie algebras".
  In both places the map induced by \(\mathrm{Ad}(n_F)\) on the reductions
  is \(\mathrm{Ad}(\pi_N(n))\), which depends only on \(n\). The source
  states this Lie compatibility without a separate proof.

The group diagram alone does not determine the action on Lie lattices. For
example, take split \(\mathrm{SL}_2\) and a point \(v\) inside an alcove
with \(\alpha(v)=1/2\). Conjugation by a diagonal unit
\(\mathrm{diag}(u,u^{-1})\) is trivial on the reductive quotient, which is
the torus. It multiplies the positive root line at depth \(1/2\) by
\(\bar u^{2}\), which can differ from \(1\).

The statement is a derived chart formulation of these compatibilities, and
it asks for more than the source uses in two ways. First, it compares the
leading terms of `Chart.Coordinates` at all positions and at every rational
depth of the coordinate lattices at once. The source uses the Lie diagram
only at the pairs \((v,r)\in V^d_{(p)}\times\mathbb Z_{(p)}\) that its
integrals need. Second, the factor \(r\) lies in \(R_{d,c,+}\), the largest
normal pro-\(p\) subgroup of the fixer \(R_{d,c}\) (§3.3, p. 1768). The
statement also uses that \(r\) fixes the positions involved and acts
trivially on their leading terms, which the source does not state in this
form.

Properties 2 and 4 concern a second pair of charts `C₀`, `E₀`, with
`C₀.Restricts C h j` and `E₀.Restricts E h j'`. By `Chart.Restricts`
(module `FacetRestriction`), `j` is a closed subgroup inclusion that agrees
with the chart tori and with the coordinates of the roots in `R`. The
source uses one representative \(n_F\) in two groups only for a Levi
subgroup \(L_d\) of \(G_d\). In §5.3 (pp. 1787–1788), for
\(n\in N^{L,d}_{\mathrm{red}}\), the element \(n_F\) lies in \(L_d\), and
the argument combines diagram 3.9(4) for \(G_d\) with the Lie diagram for
the maps \(\pi^L_{d,v,r}\) of \(L_d\). The formal statement asks for this
compatibility for any pair of charts related by `Chart.Restricts`, with no
Levi hypothesis. This is also part of the derived formulation. The
isomorphism \(\xi_d\) of §3.3 identifies \(G_d\) with \(G\) only over
\(F^{\mathrm{nr}}\) and does not give an inclusion of rational groups.

The restriction to positions matters. When the chart group is not
quasi-split, \(r\) need not act trivially at other points of the chart
apartment. Property 3 assumes that \(m\) carries \(v\) to \(w\); without
this, the leading term of \(m\cdot X\) at \(w\) can depend on more than the
leading term of \(X\).

## The reduction

`Facet.normalizerTransfer_of_pairedMotion` derives
`Facet.NormalizerTransferStatement` from
`Facet.NormalizerPairedMotionStatement`. Let \(m\) realize a cell target
\(c\) through `i : U.Inclusion U₀` with `Y.C.NormalizesSplitTorus m`
(`CellTarget.Realizes`, module `FacetNormalizerCells`). Apply the statement
to the charts `Y.C`, `Y₀.C`, `Y'.C`, `Y₀'.C`, the maps `i.j`, `i'.j`, the
inclusion `i.sub` with `i.transport`, and the coordinates `Y.f`, `Y₀.f`,
`Y'.f`, `Y₀'.f`. The charts realize their transports and are normalized
by `W` by the fields of `Inherited`. Their split tori come from the
special base points through `Chart.Special.maxApartment` (module
`FacetSpecial`). The inclusion
`i'` gives `Y₀'.C.Restricts Y'.C` for the same inclusion of root sets.
The resulting \(m'\) realizes \(c\) through `i'`:

- integrality: \(m\) is integral, so by `Chart.Base.points` it fixes
  \(v_0\), that is, it carries \(v_0\) to itself (`Chart.carries_self_iff`).
  Property 1 at \(v_0\) shows that \(m'\) fixes \(v_0\), so \(m'\) is
  integral;
- the graded motion in `Y'.C`: by property 1 \(m'\) carries \(v\) to the
  target of \(c\). By `Chart.Carries.smul_mem_lattice_iff` it maps the
  lattices at \(v\) onto those at the target. For the leading terms, each
  element \(a\) of the grade at \(v\) is a leading term of `Y.f`
  (`Compact.range_eq` for the compact of `U`). If \(X\) has leading term
  \(a\), the graded motion of \(m\) sends the leading term of \(m\cdot X\)
  to the grade map of \(c\) at \(a\), and property 3 transfers this to
  \(m'\). This is `Chart.GradedMotion.of_partner`;
- the graded motion in `Y₀'.C`: the same argument with properties 2 and 4
  and the compact of `U₀`; \(v\) and the target of \(c\) are positions of
  both transports.

The normalizer condition for \(m'\) is part of the statement.
