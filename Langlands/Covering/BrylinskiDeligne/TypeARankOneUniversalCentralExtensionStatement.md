# The universal central extension of the special linear group in rank one

The module `Langlands.Covering.BrylinskiDeligne.TypeARankOneUniversalCentralExtensionStatement`
defines one proposition, `TypeARankOneUniversalCentralExtensionStatement`, in the namespace
`Langlands.Covering.BrylinskiDeligne`. It states that the rank-one Steinberg group is the
universal central extension of \(\mathrm{SL}_2(F)\) when the field \(F\) is infinite, or
finite with more than four elements and not with nine. This is Steinberg's Theorem 10 of
Chapter 7 for the root system \(A_1\). The module states the proposition and does not prove it.

## The objects

All objects come from the modules `Langlands.Covering.BrylinskiDeligne.SteinbergPresentation`,
`Langlands.Covering.KazhdanPatterson.TypeASteinberg` and
`Langlands.GroupTheory.UniversalCentralExtension`, at `r = 1`. None of them is redefined here.

- The root indices are `TypeARoot 2`, the ordered pairs of distinct elements of `Fin 2`. There
  are exactly two of them: \(\alpha=(0,1)\) and \(-\alpha=(1,0)\). The data
  `typeASteinbergData 1` have rank branch `.one`, and their opposite map swaps the pair, so it
  exchanges \(\alpha\) and \(-\alpha\).
- `TypeASteinbergGroup 1 F` is `SteinbergGroup F (typeASteinbergData 1)`. It is the group on
  the generators \(x_{\pm\alpha}(t)\), \(t\in F\), subject to
  (A) \(x_\beta(s)x_\beta(t)=x_\beta(s+t)\) and
  (B′) \(w_\beta(a)\,x_\beta(u)\,w_\beta(-a)=x_{-\beta}(-a^{-2}u)\)
  for both roots \(\beta=\pm\alpha\), all \(s,t,u\in F\) and \(a\in F^\times\), where
  \(w_\beta(a)=x_\beta(a)x_{-\beta}(-a^{-1})x_\beta(a)\). Torus multiplicativity (C) is not
  imposed.
- `typeASteinbergProjection 1 F` is the homomorphism from this group to `SL(2, F)`, which is
  Mathlib's `Matrix.SpecialLinearGroup (Fin 2) F`. It sends \(x_\alpha(t)\) to the upper
  transvection \(\begin{pmatrix}1&t\\0&1\end{pmatrix}=1+tE_{12}\) and \(x_{-\alpha}(t)\) to
  the lower transvection \(\begin{pmatrix}1&0\\t&1\end{pmatrix}=1+tE_{21}\). The module
  `Langlands.Covering.KazhdanPatterson.TypeASteinberg` proves that these matrices satisfy
  (A) and (B′) (`typeARootPoint_satisfiesSteinberg`), which defines the homomorphism, and that
  it is surjective (`typeASteinbergProjection_surjective`).
- `IsUniversalCentralExtension.{w} p`, for a homomorphism \(p:E\to G\), says two things.
  First, \(p\) is a central extension: it is surjective and its kernel lies in the center of
  \(E\) (`IsCentralExtension p`). Second, for every group `H : Type w` and every homomorphism
  \(q:H\to G\) that is a central extension, exactly one homomorphism \(f:E\to H\) satisfies
  \(q\circ f=p\). The explicit universe `w` is the universe of the competing middle groups
  \(H\).

## The statement

`TypeARankOneUniversalCentralExtensionStatement` has the universe parameters `w` and `u`. It
is the proposition: for every field `F : Type u` with
`Infinite F ∨ (4 < Nat.card F ∧ Nat.card F ≠ 9)`, the projection
`typeASteinbergProjection 1 F` is a universal central extension, tested against the central
extensions whose middle groups lie in `Type w`.

Both `TypeASteinbergGroup 1 F` and `SL(2, F)` lie in `Type u`. The universe `w` is a separate
parameter, so the statement for all `w` gives universality among the central extensions of
\(\mathrm{SL}_2(F)\) whose middle groups lie in any one universe, smaller or larger than that
of \(F\).

For a finite field, `Nat.card F` is its number of elements. On an infinite type `Nat.card`
takes the value \(0\), so the inequality \(4<\) `Nat.card F` fails for every infinite field,
and infinite fields form a separate case of the disjunction. The hypothesis therefore says
that \(F\) is infinite, or finite with \(|F|>4\) and \(|F|\ne 9\). Since the order of a finite
field is a prime power, the excluded fields are those with 2, 3, 4 and 9 elements.

## Source

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American
Mathematical Society (2016), registered as `steinberg-2016-lectures-chevalley-groups`, PDF
SHA-256 `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`. In the chapters
cited here the PDF page is the printed page plus 13.

- Chapter 7, printed p. 47 (PDF p. 60): the definitions of a central extension and of a
  universal central extension.
- Chapter 7, Theorem 10, printed p. 49 (PDF p. 62). Let \(\Sigma\) be an indecomposable root
  system and \(k\) a field with \(|k|>4\) and, if \(\operatorname{rank}\Sigma=1\),
  \(|k|\ne 9\). Let \(G\) be the universal Chevalley group, abstractly defined by the relations
  (A), (B), (B′), (C) of Chapter 6. Let \(G'\) be the group defined by (A), (B), (B′), with
  (B′) used only in rank one, and let \(\pi:G'\to G\) be the natural homomorphism. Then
  \((\pi,G')\) is a universal central extension of \(G\). The remark after the theorem,
  printed pp. 49–50 (PDF pp. 62–63), names \(\mathrm{SL}_2(4)\) and \(\mathrm{SL}_2(9)\) as
  exceptions when the restrictions on \(k\) are omitted. The proof begins on printed p. 50
  (PDF p. 63) by deducing \(G=DG\) and \(G'=DG'\) from \(|k|>4\).
- Chapter 6, the relations and Theorem 8, printed p. 43 (PDF p. 56). Relation (B′) is
  \(w_\alpha(t)x_\alpha(u)w_\alpha(-t)=x_{-\alpha}(-t^{-2}u)\) with
  \(w_\alpha(t)=x_\alpha(t)x_{-\alpha}(-t^{-1})x_\alpha(t)\). By Theorem 8(b), in rank one the
  relations (A), (B′) and (C) form a complete set of relations for the universal Chevalley
  group; the proof of Theorem 8(b), printed p. 45 (PDF p. 58), holds over every field.
- Chapter 3, printed p. 19 (PDF p. 32): \(x_\alpha(t)\) is \(\exp tX_\alpha\) acting on the
  representation space. Chapter 2, printed p. 17 (PDF p. 30): the three-dimensional simple Lie
  algebra is \(\mathfrak{sl}_2\) acting on a two-dimensional space, with \(H\) corresponding to
  \(\operatorname{diag}(1,-1)\).
- Chapter 3, table on printed p. 30 (PDF p. 43), and the computation below it: the universal
  group of type \(A_l\) is \(\mathrm{SL}_{l+1}\), obtained from the natural representation of
  \(\mathfrak{sl}_{l+1}\).

## Relation to the source

The proposition is Theorem 10 for \(\Sigma=A_1\). This root system consists of one root
\(\alpha\) and its opposite, and it is indecomposable. Its universal Chevalley group over
\(k\) is \(\mathrm{SL}_2(k)\) (table on printed p. 30), constructed from the natural
representation of \(\mathfrak{sl}_2\) on \(k^2\) with \(X_\alpha=E_{12}\) and
\(X_{-\alpha}=E_{21}\). Since \(E_{12}^2=E_{21}^2=0\), \(x_\alpha(t)=\exp tE_{12}=1+tE_{12}\)
and \(x_{-\alpha}(t)=1+tE_{21}\): the upper and lower transvections, which are the images
of the generators under `typeASteinbergProjection 1 F`. So the natural homomorphism \(\pi\) of
Theorem 10 is `typeASteinbergProjection 1 F`, with the matrix group \(\mathrm{SL}_2(F)\) in
place of its abstract presentation by (A), (B′) and (C). By Theorem 8(b) that presentation
maps isomorphically onto \(\mathrm{SL}_2(F)\), compatibly with the generators.

In rank one Theorem 10 includes (B) among the relations of \(G'\). For \(\beta\ne-\alpha\) this
forces \(\beta=\alpha\), and no positive combination \(i\alpha+j\alpha\) is a root, so (B) says
only that \(x_\alpha(t)\) and \(x_\alpha(u)\) commute. This follows from (A), and
`TypeASteinbergGroup 1 F` is presented by (A) and (B′) alone, as Chapter 6 presents \(G'\) in
rank one.

An infinite field satisfies Steinberg's conditions \(|k|>4\) and \(|k|\ne 9\). The hypothesis is
written as a disjunction because `Nat.card` does not measure infinite types.

## Relation to the abstract rank-one statement

The module `Langlands.Covering.BrylinskiDeligne.SteinbergRankOneUniversalStatement` defines
`SteinbergRankOneUniversalStatement`, the rank-one case of Theorem 10 with the abstract
torus-defect quotient `TorusDefectQuotient F D` (relations (A), (B′) and (C)) as base group,
for any rank-one presentation data `D` whose indices are one root and its distinct opposite,
under the same hypothesis on the field. The data `typeASteinbergData 1` are such data. The
present proposition has \(\mathrm{SL}_2(F)\) itself as base group, which is Steinberg's
statement for type \(A_1\).

The two are related through the factorization
`typeASteinbergProjection r F = (typeATorusQuotientProjection r F).comp (SteinbergGroup.toTorusDefectQuotient (typeASteinbergData r))`,
proved as `typeASteinbergProjection_eq_comp` in
`Langlands.Covering.KazhdanPatterson.TypeASteinberg`. For `r = 1` the first factor
`typeATorusQuotientProjection 1 F` sends the generators of the torus-defect quotient to the
transvections, and Theorem 8(b) says that it is an isomorphism onto \(\mathrm{SL}_2(F)\).
Composing a central extension with an isomorphism of base groups gives a central extension,
and this respects homomorphisms over the base. So, given that \(\mathrm{SL}_2(F)\) is
presented by (A), (B′) and (C) on the transvections, the present proposition is
`SteinbergRankOneUniversalStatement` for `D = typeASteinbergData 1`, transported along this
isomorphism. This module contains neither that presentation nor the transport.
