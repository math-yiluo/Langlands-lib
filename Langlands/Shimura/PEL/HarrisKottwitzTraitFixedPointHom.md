# The represented morphisms underlying trait fixed points

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer.
Math. Soc. 5 (1992), §16, p. 429, expresses the Frobenius image of a
geometric point by applying the residue-field cardinality power to its
coefficients. The \(j\)-th power acts on the coefficients by
\(x \mapsto x^{(\#k)^j}\), where \(k\) is the residue field of the chosen
place. `traitResidueFrobenius` is this automorphism on the local residue
closure. `traitGeometricFrobenius` is its spectrum map over the prime-local
base.

`traitFixedPointHomEquiv` identifies the geometric points that occur in a
trait fixed-point sum with morphisms from `traitGeometricBase` to the
prime-local source of the correspondence. The condition on those morphisms
is equality of the first image and the second image precomposed by
`traitGeometricFrobenius`.

The equivalence uses the pullback squares from the prime-local scheme to the
trait and its geometric special fibre. On the geometric special fibre the
base-changed Frobenius is the geometric residue action followed by absolute
Frobenius. Naturality moves the absolute Frobenius through the geometric
point to the spectrum of the residue closure. Projection to the trait model
erases the geometric residue action. The projection to the prime-local
scheme therefore gives the required Frobenius precomposition. Both legs in
the geometric fixed-point condition also have the same projection to the
residue closure, so the pullback property recovers equality on the fibre.
