# Linear sections at simple members

Arthur, *The Endoscopic Classification of Representations*, §3.4,
(3.4.11), pp. 150–151, describes compatible families by simultaneous
matching from one source. See also §2.1, Corollary 2.1.2, pp. 61–62
for the local image and §3.5, Corollary 3.5.3, p. 163 for the use of
a prescribed simple member. The unitary analogues are in Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv v5, §3.1, Proposition 3.1.1(b), (3.1.9), p. 44,
and §4.3, pp. 95, 99–100.

`SimpleSectionsStatement` gives a linear choice of representatives in
this description. Fix a simple member \(e\) of the given Hecke family.
For each test \(g\) at \(e\) it gives a source \(f(g)\) and a finitely
supported compatible family \(s(g)\), both depending complex linearly
on \(g\). With \(T_d\) the given transfer and \(I_d\) the stable image
at member \(d\), they satisfy
\[
 s(g)_e=g,\qquad T_df(g)=I_ds(g)_d,\qquad
 f(g)=0\iff I_eg=0.
\]
For \(d\ne e\), \(s(g)_d=0\) precisely when \(T_df(g)=0\). Thus the
support is as small as possible for this source and prescribed member.
This strengthening follows from linear splitting over \(\mathbb C\).
It carries no continuity assertion. The statement also gives `Lifts`,
surjectivity, and `Embeds` for any spectral side whose family and test
identifications intertwine the two member maps.

The source is connected reductive with trivial central subgroup and
identity local symmetries. The twist separates the adelic factors by the
product level hypotheses. The test used to start assembly has value one
at the identity. Transfer and the stable image use the same measures,
unit conventions and row comparisons as the given `BlockRealization`
and `FromLocal`. No scalar is inserted in the matching equation.

At every finite completion `ClassicalAt` requires simultaneous geometric
transfer, the row comparison and one of four chart descriptions.
`AtCompletion` uses the given local field as a \(p\)-adic field at its
residue characteristic. It permits split type B or C, even orthogonal
with a top reflection, unitary over a quadratic field, or general linear
at a split unitary place. In the quadratic case the chart condition
must hold for every system reading the prescribed blocks. These are
hypotheses on the local data, including the regular projection and
relevance conditions of `SimpleClassical.Charts`. The joint infinite
model, admissibility, symmetric transfer and the results listed as
premises remain inputs. The conclusion applies separately to each
chosen embedding and each simple member.
