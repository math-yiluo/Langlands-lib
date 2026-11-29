# The Steinberg relations for the canonical lifted transvections

In a central extension of the special linear group with kernel killed
by a degree nonzero in the field, each root has a canonical additive
lift. If a base element commutes with a root group, any of its lifts
commutes with that root lift. This follows by conjugation at the
parameter divided by the degree and taking powers.

For consecutive roots, compute the commutator first at the divided
parameter. It has the same projection as the exterior root lift.
That projection commutes with the first root group, so the commutator
with a degree-th power is the degree-th power of the commutator.
The kernel exponent identifies this power with the power of the
exterior root lift. This verifies the nonopposite commutator relations
in higher rank. In rank one the canonical Weyl word conjugates a root
lift to the opposite root with the parameter scaled by the ratio of
its two column units.

`typeASteinbergCoverHom` is the resulting map from the Steinberg
presentation. Its composite with the supplied extension projection is
the actual Steinberg matrix projection. The relators are in Steinberg,
*Lectures on Chevalley Groups*, Chapter 3, Lemma 15, printed pp. 19–20
(PDF pp. 32–33), and Chapter 6, Theorem 8, printed pp. 43–45
(PDF pp. 56–58). The canonical lift argument follows the root words and
finite-exponent unipotent normalization in Banks, Levy and Sepanski,
*Block-compatible metaplectic cocycles*, §1, printed pp. 134–138
(PDF pp. 4–8), and §2, Lemma 1, printed p. 140 (PDF p. 10).
[Banks–Levy–Sepanski DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
