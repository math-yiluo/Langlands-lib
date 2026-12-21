# The ordinary Arthur plane with the GL₂ cut distribution

`PadicPlane.cuts_application` specializes the two character comparisons
of AGIKMS §5.4 to the Arthur plane of the split odd orthogonal group
$\mathrm{SO}_3$. The Weil group and the GL chart use the same p-adic
field. The comparison is conditional on the representation data and
matching of tests described below.

## The standard representation

`PadicPlane.Standard` concerns a `GLComparison` for the canonical
topological data of the field. It specifies the ordinary pinned twist
and identity extensions on the source and target. In the source complex,
the target pulled back along the target chart must be inequivalent to
the input and occur in its complete-flag induction after Jacquet
restriction. Irreducibility follows from the target packet model.

In degree two `Standard.detects` uses `GLComparison.detects_borel` to
compute the sign $-1$. The two-block support and the identification of
the last quotient follow from the constituent calculation. This sign is
also the block sign in `LocalSystem.arthurSigns`. Consequently the GL
comparison normalizes the actual sum `Z.cuts` over invariant cuts, using
the target Haar measure in the GL chart.

## Packet and transfer

The application uses a local system, an ordinary catalog and
`PadicPlane.Data` in degrees at most two. The assumptions `Below` and
`Early` give the tempered input at the exchanged plane by the degree
boundary theorem. The tempered packet bijection gives multiplicity
freedom there. The split even endpoint is identified with the linear
automorphisms of the zero vector space, so `localIndex` converts between
the row and point conventions.

`ordinary_closed` applies factor closure using the catalog's Weil
twists. Under `OrdinaryPlane` the two ordered factors are the main key
and an odd degree-zero key, in the order specified by the component
representative. The main `InducedPacket` supplies the occurrence
equivalence and distinct minimal constituents. The endpoint hypothesis
gives the trivial torus at $\mathrm{SO}_1$. Together they realize both
orders in `PlaneRows`.

Finally `LocalSystem.plane_of_rows` applies the principal and endoscopic
matching transposes to these same rows. The result includes both
character identities in the row and point conventions, `ArthurTrace`,
multiplicity freedom, the prescribed pairing and the formula
$$
\widetilde\Theta_x(f)=-Z.\mathrm{cuts}(f).
$$
The theorem requires the two matching transposes for this packet and
this cut distribution. It does not construct matching tests.
