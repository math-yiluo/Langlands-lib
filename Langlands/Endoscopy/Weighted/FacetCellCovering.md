# Parabolic cells: covering, paired representatives and orbit comparison

The module splits `Facet.NormalizerCellsStatement` (module
`FacetNormalizerCells`) into three statements. They follow Waldspurger's
proof of Lemma 3.11 in *Endoscopie et changement de caractéristique :
intégrales orbitales pondérées*, Ann. Inst. Fourier 59 (2009), p. 1775.
That proof combines the classical description of
\(Q(F)\backslash G(F)/G_v\) in one field with the map \(n\mapsto n_F\)
of §§3.8–3.9 (pp. 1772–1774), which compares fields. The statements are:

- `Facet.CellCoveringStatement`: in one field, finitely many
  realizations of cell targets have parabolic cells covering \(G(F)\);
- `Facet.PairedRealizationStatement`: a realization in either field can
  be exchanged, without changing its cell, for a cell target realized in
  both fields;
- `Facet.CellOrbitComparisonStatement`: for cell targets realized in
  both fields, the relation "a rational point of the parabolic carries
  one target to the other" is the same in the two fields.

The module proves the group theory of the parabolic cells and the
reduction `normalizerCells_of_covering`: the three statements imply
`Facet.NormalizerCellsStatement`. It states the three statements and
does not prove them.

## Selecting a common partition

`exists_common_partition` is a statement about finite families of sets.
Let \(X_1,\dots,X_m\) be subsets of \(\alpha\) and \(X'_1,\dots,X'_m\)
subsets of \(\beta\). Assume:

- the \(X_j\) cover \(\alpha\) and the \(X'_j\) cover \(\beta\);
- two members of either family that meet are equal;
- \(X_j=X_{j'}\) if and only if \(X'_j=X'_{j'}\).

Then some subfamily \(s:\{1,\dots,b\}\to\{1,\dots,m\}\) partitions both
types: every \(a\in\alpha\) lies in \(X_{s(j)}\) for exactly one \(j\), and
likewise for \(\beta\). The proof keeps the indices \(j\) such that no
smaller index \(j'\) has \(X_{j'}=X_j\). For any index, the least index
with the same set is kept. This gives the covering. Two kept indices
with meeting sets have equal sets, hence are equal. The third assumption
transfers both facts to the primed family.

## Points of the parabolic and cells

For a parabolic `J : Y.Parabolic T q` with Levi chart `J.L` and radical
`J.U`, `Inherited.Parabolic.unipotent_mul_levi` moves a radical point to
the right of a Levi point. It is \(b\,l=l\,c\), obtained from
`levi_mul_unipotent` (module `FacetFaceRadical`) for \(l^{-1}\). Hence the
products \(l\,b\) of the images of Levi points and radical points form a
subgroup `Inherited.Parabolic.leviRadical` of \(G(F)\): products and
inverses are rewritten with this relation (`mem_leviRadical`).

The cell `J.cell U n` (module `FacetDoubleCosets`) is the set of \(g\)
with \(n^{-1}(lb)^{-1}g\in G_v\) for some \(l,b\), where
\(G_v=\) `U.compact.K`. That is, it is the double coset \(Q(F)\,n\,G_v\),
with \(Q(F)\) taken as the subgroup `leviRadical`:

- `mem_cell_iff` rewrites membership with a point of `leviRadical`;
- `self_mem_cell`: \(n\) lies in its cell;
- `cell_eq_of_mem`: if \(g\) lies in the cell of \(n\), then \(g\) and
  \(n\) have the same cell. If \(n^{-1}p_0^{-1}g\in G_v\), the factors
  \(pp_0\) and \(pp_0^{-1}\) pass between the two descriptions;
- `cell_eq_of_mem_of_mem`: two cells meeting in a point are equal.

`cell_eq_iff` is the cell criterion. Let \(n_1\) carry \(v\) to \(w_1\)
and \(n_2\) carry \(v\) to \(w_2\) (`Chart.Carries`). Then the cells of
\(n_1\) and \(n_2\) are equal if and only if some product \(lb\) carries
\(w_1\) to \(w_2\). Suppose the cells are equal. Then \(n_2\) lies in the
cell of \(n_1\), so \(n_1^{-1}(lb)^{-1}n_2\) fixes \(v\) (`U.full`,
`Chart.carries_self_iff`). Composing with \(n_2^{-1}\) and \(n_1\)
(`Chart.Carries.trans`, `Chart.Carries.symm`) shows that \((lb)^{-1}\)
carries \(w_2\) to \(w_1\). Conversely, if \(lb\) carries \(w_1\) to
\(w_2\), then \(n_1^{-1}(lb)^{-1}n_2\) carries \(v\) to itself. So \(n_2\)
lies in the cell of \(n_1\), and `cell_eq_of_mem` applies.

## The statements

The three statements have the hypotheses of
`Facet.NormalizerCellsStatement`. These are the good characteristic
bound, invariant Euclidean frames, the position conditions for \(v_0\)
and \(v\) in both transports, inherited realizations `Y`, `Y₀` with a
parabolic `J`, a full fixer `U` of \(v\) and an inclusion
`i : U.Inclusion U₀`. The two-field statements also have the same data
`Y'`, `Y₀'`, `J'`, `U'`, `i'` over a second field \(F'\) with the same
residue field, the same root sets and the same residual action `Z`.
Realizations are `CellTarget.Realizes` (module `FacetNormalizerCells`):
integral points that are graded motions from \(v\) to the target, in the
chart and, through the inclusion, in the enclosing chart.

`Facet.CellCoveringStatement` concerns one field. It asks for a number
\(b\), cell targets \(c_1,\dots,c_b\) and points \(n_j\in G(F)\) with
\(n_j\) realizing \(c_j\) through `i`, such that every \(g\in G(F)\)
lies in some cell `J.cell U (n j)`. Uniqueness is not required.

`Facet.PairedRealizationStatement` has two parts, one for each field. If
\(n\in G(F)\) realizes a cell target \(c\) through `i`, there are a cell
target \(c'\), a realization \(m\in G(F)\) of \(c'\) through `i` and a
realization \(m'\in G(F')\) of \(c'\) through `i'`, together with a
product \(lb\) in \(G(F)\) that carries the target of \(c\) to the target of
\(c'\). The second part is the same with the roles of the two fields
exchanged. By `cell_eq_iff`, the carrying condition says that \(m\) and
\(n\) have the same cell. The grade maps of \(c\) itself are not required
to be realized in the other field.

`Facet.CellOrbitComparisonStatement`: let \(c_1,c_2\) be cell targets
realized by \(n_1,n_2\in G(F)\) through `i` and by
\(n'_1,n'_2\in G(F')\) through `i'`. Then some product \(lb\) in \(G(F)\)
carries the target of \(c_1\) to the target of \(c_2\) if and only if some
product \(l'b'\) in \(G(F')\) does. By `cell_eq_iff`, it says that the
cells of \(n_1\) and \(n_2\) are equal exactly when the cells of
\(n'_1\) and \(n'_2\) are.

## Relation to the source

In Waldspurger's notation, \(N_{d,F}\) is the normalizer of the maximal
split torus. The proof of Lemma 3.11 quotes the classical bijection of
\(N^L_{d,F}\backslash N_{d,F}/(N_{d,F}\cap G_{d,v})\) with
\(Q_d\backslash G_d/G_{d,v}\). It then translates this bijection through
\(n\mapsto n_F\), from the reduced normalizer \(N^d_{\mathrm{red}}\) to
\(N_{d,F}\). By §3.9 this map is compatible with the actions on the
apartment. It induces the field-independent maps
\(\mathrm{Ad}\circ\pi_N(n)\) of reductive quotients (diagram 3.9(4)).
It sends \(N^d_{\mathrm{red},v_d}\) into the special compact \(K_d\)
(p. 1775).

- `Facet.CellCoveringStatement` is the surjectivity in Lemma 3.11 for one
  field. The double cosets \(Q_d\,n_F\,G_{d,v}\), \(n\in M\), cover
  \(G_d\). The representatives \(n_F\) are integral, move \(v\) to
  \(n_R(v)\) and induce the maps of diagram 3.9(4). It is also the one-field
  case of `Facet.NormalizerCellsStatement`: take \(F'=F\) and the same
  data twice, and keep the covering.
- `Facet.PairedRealizationStatement` is the choice of common
  representatives. The cell of a realization \(n\) is
  \(Q_d\,\mu_F\,G_{d,v}\) for some \(\mu\in M\). Then \(\mu_F\) and
  \(\mu_{F'}\) realize one cell target: the target \(\mu_R(v)\) and the
  maps of diagram 3.9(4). It also follows from
  `Facet.NormalizerCellsStatement`. The realization lies in one cell of
  the paired family, and `cell_eq_of_mem` with `cell_eq_iff` gives the
  carrying point.
- `Facet.CellOrbitComparisonStatement` is the injectivity in Lemma 3.11,
  compared between the fields. A realized target \(w\) is the image of
  \(v\) under a point of \(G(F)\), and both lie in the apartment. By
  Bruhat–Tits, *Groupes réductifs sur un corps local I*, Publ. Math.
  IHÉS 41 (1972), Prop. 7.4.8, it is then the image of \(v\) under a point
  of \(N_{d,F}\). By Proposition 3.8 and §3.9 this point may be taken to
  be \(\mu_F\) for some \(\mu\in N^d_{\mathrm{red}}\). Then
  \(w=\mu_R(v)\) is also the image of \(v\) under \(\mu_{F'}\). A point of
  \(Q_d\) carries \(\mu^1_R(v)\) to \(\mu^2_R(v)\) exactly when
  \(\mu^1_F\) and \(\mu^2_F\) have the same double coset. By the classical
  bijection, this happens exactly when they have the same class in
  \(N^L_{d,F}\backslash N_{d,F}/(N_{d,F}\cap G_{d,v})\). Through
  \(n\mapsto n_F\) this is the same condition on \(\mu^1,\mu^2\) for both
  fields. This statement is not a consequence of
  `Facet.NormalizerCellsStatement`, which does not compare the cells of
  realizations of one target in the two fields.

## The reduction

`normalizerCells_of_covering` takes `Facet.CellCoveringStatement` in the
universes of both fields, `Facet.PairedRealizationStatement` and
`Facet.CellOrbitComparisonStatement`. It proves
`Facet.NormalizerCellsStatement`.

1. The covering statement gives realizations \(n_j\) in \(F\)
   (\(j<b\)) and \(p_k\) in \(F'\) (\(k<b'\)) whose cells cover the two
   groups.
2. The paired realization statement replaces each \(n_j\) and each
   \(p_k\) by a cell target realized in both fields. By `cell_eq_iff` the
   replacement has the same cell, in \(F\) for the \(n_j\) and in \(F'\)
   for the \(p_k\). Appending the two lists (`Fin.append`) gives \(b+b'\)
   cell targets realized in both fields. Their cells cover \(G(F)\) and
   cover \(G(F')\).
3. Two cells of this family in one field are equal if they meet
   (`cell_eq_of_mem_of_mem`). By `cell_eq_iff` on both sides and the orbit
   comparison statement, two members have equal cells in \(F\) exactly
   when they have equal cells in \(F'\).
4. `exists_common_partition` selects a subfamily whose cells partition
   both groups. Its cell targets, with the realizations in the two
   fields, are the data required by `Facet.NormalizerCellsStatement`.
