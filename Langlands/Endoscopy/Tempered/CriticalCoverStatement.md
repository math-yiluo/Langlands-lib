# The finite set of simple sites at the critical Hecke class

`CriticalCoverStatement` specializes the determinant obstruction of
`HeckeDeterminantStatement` to the site labels in `SiteParity.Data` and the
cover required by `FamilyTraces`. The reason for keeping the label is the
choice of a plane and a companion in the critical comparisons of Arthur,
§6.4, pp. 330–332, and Mok, §7.4, pp. 201–204.

Fix the actual family \(J\), linear parameter \(\varphi\), and distinguished
simple site \(e\). Assume the additive determinant of the underlying formal
sum of \(\varphi\) equals the site character of \(e\).
`CriticalTrace.ReadsCharacters` allows either of the following inputs.

* The character is constant on the simple sites. This includes the choice
  of the trivial character group for the two unitary embeddings.
* The transfer determinants are given by `J.Determinants`, and the signed
  constant coefficient for \(\varphi\) gives a Hecke character \(\eta\)
  as in `HeckeParameter.HasDeterminant`. A common function reads the
  character of each site from its transfer determinant and the additive
  determinant of the formal sum from \(\eta\). Equality suffices for this
  use of the function. It need not be injective.

There is a finite set \(U\) consisting of exactly the sites of the character
of \(e\). It contains \(e\) and has at most two elements. At the Hecke
class of \(\varphi\), all other sites satisfy `Excluded`, and \(U\) gives
`FamilyTraces.Covers` at every radius. In particular this applies at
the radius of \(\varphi\). A selected pair of distinct sites with that
character gives \(U\) itself in either ordering. Sites in \(U\) can have
empty fibres. The assertion supplies neither a prediction on them nor
the local or spectral factors of the expansion.
