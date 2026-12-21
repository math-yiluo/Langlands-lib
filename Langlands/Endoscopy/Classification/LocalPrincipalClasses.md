# Rational class coverage for the principal Jacquet comparison

`PacketTable.GLComparison.PrincipalClassesStatement` asserts that
`A.ClassDescent` implies `A.CosetTransport` when the ambient twist is an
involution and the connected ordinary group is second countable. This
criterion concerns rational representatives, root and pairing data,
levels and measures. It does not assert their existence.

## Classes on a single coset

In `Descent.ClassCover` let $V=i^{-1}(K)$ be the Levi level, $S=Vh$
and $f(m)=i(zm)$. Here $i$ is the Levi embedding and $z$ is the central
translate. Fix indexed lists of ambient and Levi orbits and a relation
on their indices. The condition requires all of the following.

* The level is strict at $zh$ in the sense of `LocalPrincipalStrict`.
* Each rational class meeting $f(S)$ occurs at most once in the ambient
  list. The analogous condition holds on $S$ for the Levi list.
* Each Levi class in the list meeting $S$ corresponds to an ambient entry
  with related index. `Descent.Corresponds` includes conjugacy at the
  translate, compatible centralizer measures and the discriminant ratio.
* If an ambient class in the list contains $f(m)$ for $m\in S$, the Levi
  list represents the rational class of $m$.

These conditions suffice for the bijection on contributing indices.
Indeed `Descent.StrictOrbitStatement` identifies the ambient classes
meeting the lifted coset with those meeting $f(S)$. The forward
correspondence gives a map from contributing Levi entries. If two have
the same image, choose representatives in $S$. Their images are
conjugate in $(K\cap i(M))i(zh)$. Levi separation forces the conjugator
to belong to $i(M)$, so the representatives are conjugate in $M$ after
canceling the central translate. Distinctness gives injectivity. The last
coverage condition and ambient distinctness give surjectivity.
`StrictOrbitStatement` also supplies `Descent.Transports` for each pair.

## Passage to all levels

`A.ClassDescent` uses contracting levels with compact inverse images,
the same finite lists of rows and the same map of twisted source indices
as `A.CosetTransport`. It imposes right invariance of the Haar measures
on the two ambient groups and on the relevant Levi groups. The twisted
cover includes all contributing Weyl labels together, with the prescribed
map as the relation. Ordinary covers are separate for each relevant
label. The condition `Row.TranslatedFactors` of
`LocalPrincipalTranslatedFactors` accounts for the transfer factors.
`CutLevi.Level.ambient` pulls the GL level into the coordinates of the
matching row using the inverse target isomorphism. The Levi chart
identifies its inverse image with the level used in `CutLevi.Level.base`.
The chart half moduli give the inverse weights in the image tests.

The criterion combines the rational descent method of Labesse,
*Fonctions élémentaires et lemme fondamental pour le changement de base
stable*, Duke Math. J. 61 (1990), §2, pp. 521–522, with the translated
matching classes and central character calculation of Xu, *On the
cuspidal support of discrete series for p-adic quasisplit Sp(N) and
SO(N)*, arXiv:1504.08364, Appendix C, application of Casselman's formula.
The list indexing follows Xu, *On Mœglin's parametrization of Arthur
packets for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, (A.2) and
the relevance discussion after Proposition A.4.
