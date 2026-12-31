# Comparing both component maps by inversion

`descentEllipticXi` proves `DescentEllipticXiStatement`. For the full
centralizer \(Z\) the quotient used by `Components.Image` takes the
identity-component subgroup on the left. The descent quotients take it
on the right. For \(H\) the image of the identity component, inversion
sends \(gH\) to \(Hg^{-1}\). This compares the global order in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.2, pp. 788–789, with `Components.orders Z F` over the
number field itself.

On rational points, `rationalCoeffEquiv_map` shows that passing from
sections to coefficient points carries the image of \(Z^\circ(F)\) onto
the subgroup `Components.identityPoints Z F`. Thus `QuotientGroup.congr`
followed by inversion gives the rational comparison. Over \(\bar F\),
inversion commutes with each Galois automorphism. Checking the fixedness
condition on inverse representatives gives the restricted equivalence
`fixed`. It transports finiteness from `Components.finite_fixed`. The
extension of coefficients is a homomorphism and preserves inversion,
so both routes take a rational section \(u\) to the class represented
by \(\operatorname{geometricPoint}(u)^{-1}\) in `Components.Fixed Z F`.
Injectivity of inversion on cosets gives the equivalence in `extension`
for every fixed class.

For the numerical part, transport the cardinality in
`DescentRationalXiStatement` across both equivalences. Write \(m=kr\),
where \(m\) and \(r\) are the fixed and rational orders, respectively, and
\(k\) is the `Nat.card` of the kernel of \(H^1(F,Z^\circ)\to H^1(F,Z)\). The bounds in
`Components.orders_bounds` give \(0<r\le m\), so \(k\) is positive and
the kernel is finite and nonempty. Cancelling \(r\) over the rationals
gives \(r/m=k^{-1}\). The inclusion `Components.toFixed` is injective with
finite codomain, so it is surjective exactly when the orders agree.
Cancelling the positive rational order over the natural numbers gives
\(k=1\), equivalent to the kernel being a subsingleton. Finally \(m=1\)
forces both factors to divide one, and the converse follows from the
product formula. Thus the fixed order is one precisely when the rational
order is one and `Components.toFixed` is surjective.
