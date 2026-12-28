# Recovering twisted values from related sums

Fix a real chart $e$ of signs $z$, orthogonal blocks $B$ and an ordered presentation up to nonemptiness. Let $a$ denote the alternating signs, and write $[r]$ for the image of $r$ under `toRotationDual` followed by `supportComponent`. For an array $f$ of complex values on the oriented classes, `TwistedComparison` requires

$$
 \sum_X \langle X,[r]\rangle_a f(X)
 = \operatorname{relatedSum}\bigl(c,\operatorname{blockFactor}(a,t,r,u),b,u\bigr)
$$

for every auxiliary sign vector $r$ and every section $c$ at $r$. The pairing is `alternatingPairing`. The sum on the right is the finite expression of `EllipticSliced` for the endoscopic side with block factors.

Assume the support signs biject the oriented classes with the assignments of signature $z$. Assume also that a complex chart of signs $t$ over the same real form realizes a full orthogonal element at the compact coordinates $u$, that the eigenvalues are distinct, and that $b$ vanishes on the distinguished plane. Then `twistedComparison_iff` identifies the unique solution with `twistedValue` of `ProductRealRotationTwistedSum`.

* For existence, take real Weyl representatives from `EllipticSum.representatives` and any section at $t$. Evaluate the transform using `alternatingTransform_twisted`. The conjugated coordinates satisfy `EllipticSum.conjugate_coordinates`, so `EllipticSliced.compare_sums` gives the formula for every section at $r$.
* For uniqueness, every occurrence class has a sign lift and every lift admits a section by `EllipticSum.exists_section`. Thus the transforms agree everywhere. `alternatingTransform_injective` follows by applying `alternatingTransform_inversion` at each oriented class.

Given any solution, `TwistedComparison.relatedSum_eq` proves equality of the right sides for arbitrary choices of section and for $r'=\pm r$ by `toRotationDual_eq_iff`. The calculation concerns finite character expressions. It makes no identification of $f$ with traces on extensions to the full orthogonal group.
