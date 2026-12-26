# Stable descent at a unique Jordan coordinate

Arthur, *A stable trace formula II. Global descent*, §1, pp. 13–15,
(1.7) and (1.9), and §2, p. 25, (2.9), give rise to two operations on
the stable unipotent labels. There is the choice of a representative of
the local Jordan orbit, and there is a sum over a global component orbit.
Both simplify for a simply connected derived group.

At a `StableSliceData` assume first that the full centralizer of the
global quotient point is connected. By `connected_localCentralizer`
its localizations have connected full centralizers. Each local
component scheme thus has trivial group of rational points. Every
element of the local product acts by the identity, so every label in
the Jordan orbit equals `coordinate`. When the quotient has simply
connected derived group, the centralizer hypothesis follows from
`semisimpleCentralizer` applied to the semisimple projected point.
Together with `jordan_iff` this characterizes the coordinate by the
transported stable distribution.

For a `StableSum` the function `singleSummand` takes the weight of (1.7)
times the descendant stable elliptic coefficient at that recovered
coordinate, with the usual zero extension at indicator zero. Under
simple connectedness of the quotient derived group, the chosen starting
label equals that coordinate by the preceding result. In addition the
global orbit normalization reduces to one coefficient. Thus this
summand equals the one with the full orbit sum. The place set contains
the infinite places by the test space hypothesis, so the stable fibre
has at most one element. In particular the finite support condition is
automatic even when the fibre is empty.

`TrivialQuotient.SingleStable` specializes the resulting expression to
the identity extension. It sums over stable semisimple lifts in the
original quasi-split component. For simply connected derived group,
`singleStable_iff` proves its equivalence to `StableSum.Formula` on the
same data. These are identities for specified choices as described in
`StableSum`. The equivalence does not establish either side separately.
