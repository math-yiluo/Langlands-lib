# Local constancy of the transfer factor along matching pairs

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.1–2 (pp. 28–33), express the relative factor through a product
over root orbits and a pairing of classes. The following sufficient
criterion for the [regular rows](RegularForward.md) of I.2.4 (pp. 34–35)
is derived from that [bifactor formula](Bifactor.md). As there, the
discriminants belong to the orbital integrals.

Let \(x(t)\) be a family of matching pairs near a parameter \(a\).
`Bifactor.Variation` uses **one** comparison pair \(y\), which may lie
outside the family. It controls the roots at \(x(t)\) and the pairing
for \((x(t),y)\). No continuity of a chosen absolute normalization is
required.

## Root characters

`RootTerm.Motion` fixes the field, type, dual norm, \(a\)-data and
\(\chi\)-data of a root orbit at the center. The root norm varies in
the units, continuously at \(a\) after inclusion in the field. The
field topology makes it a topological division ring, the multiplicative
group is nonarchimedean and the character is continuous.

Each of the four expressions in `rootArgument` is continuous at \(a\)
in these coordinates. The continuous complex character is locally
constant by `RankinSelberg.isLocallyConstant_of_continuous_complex_character`.
The topology on units is induced by the inclusion, so a neighborhood
in the field suffices to keep the character fixed whenever the nearby
argument is nonzero. `RootProduct.Variation` supplies that nonvanishing
and identifies the nearby terms by field isomorphisms preserving their
data. Evaluating the four expressions commutes with these isomorphisms.
Intersecting finitely many neighborhoods and reindexing the product by
the given equivalence of root orbits proves constancy of \(\Delta_{II}\).

## The joint pairing

Write \(p\) for the pairing data at \((x(a),y)\), \(c\) for the
geometric cycle and \(d\) for the dual cycle there.
`PairingTerm.Variation` uses a homomorphism \(\lambda\) from a
nonarchimedean group \(H\) to cochains of the fixed geometric complex.
Both \(\lambda(h)\) and \(c\lambda(h)\) must be cycles. The assumptions
are continuity of \(h\mapsto\langle\lambda(h),d\rangle\) and a function
\(z(t)\to 1\) in \(H\). Near \(a\), the data for \((x(t),y)\) must be
related to \((c\lambda(z(t)),d)\) by `Bifactor.PairingRestriction`.
This permits adjoint maps of complexes and changes by boundaries on both
sides.

Explicitly, let \(f\) map the central geometric complex to the nearby
one and let \(g\) map the nearby dual complex back. Up to boundaries
the new geometric cycle is \(f_*(c\lambda(z(t)))\), and \(g_*d_t=d\)
for the nearby dual cycle \(d_t\). Thus the contribution on the nearby
side is
\[
 \langle c,d\rangle^{-1}
 \langle\lambda(z(t)),d\rangle^{-1}.
\]

The pairing axioms make evaluation against \(d\) on this family of
cycles a character of \(H\). It is trivial near the identity. The two
boundary identities and adjointness identify the transported pairing
with the initial pairing times this character at \(z(t)\). Taking
inverses gives constancy of `deltaImp`. Thus for any factor satisfying
the ratio law, \(\Delta(x(t))\Delta(y)^{-1}\) is constant near \(a\).
Cancelling the fixed unit proves `Bifactor.Variation.constant`.

## Regular matching rows

`LocalMatching.extend_constant` evaluates the extension by zero on the
matching locus. `LocalMatching.branchOfVariation` combines this result
with `BranchData.ofFullTrack` to construct a `Branch` over a locally
compact parameter space. The target points must be continuous at the
center. The construction requires a local enumeration by the central
representatives, a family of matching pairs agreeing locally with each
track and carrying the above variation data, and `Source.FullTrack` on
each source track. The latter supplies constancy of the measured source
integrals. Constructing such charts and identifying the complexes in
particular endoscopic data remain geometric inputs.
