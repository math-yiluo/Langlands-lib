# Equivalence for simultaneous z-extensions at infinity

`Arch.Weil.lsZPointEquivalence` proves
[`LSZPointEquivalenceStatement`](ArchEquivalence.md) for the prescription
of Langlands and Shelstad, *On the definition of transfer factors* (1987),
§4.4, pp. 33–34. The comparison takes two compatible presentations and
their given equivalences, including the connected multiplier of §1.2(iii).
It sends each lifted endoscopic point $h$ to $\beta(h)$ and keeps the
inner-form arguments fixed.

## Comparing the image tests

The proof uses [`Weil.PointTransport.image_iff`](WeilLSZPointEquivalenceProof.md)
twice. The auxiliary lemma `ls_identify_map` substitutes equal ambient
pinnings before identifying the lattice maps, whose target types depend
on those pinnings.

* For each possible lift $t$ of $g$, the projection to $g$ and the lifted
  twist are common. Transport by $\beta$ identifies the upstairs image
  conditions. Thus exactly the same $t$ satisfy the two matching tests.
* For strong $G$-regularity, the projection of $\beta(h)$ is the image
  under $\alpha$ of the projection of $h$. The downstairs image conditions
  are equivalent by transport under $\alpha$, with the same strongly
  regular quasi-split point as witness in either direction.

## Relative values

If the first pair has a match, take any such lift and the matching
reference lift supplied by the first evaluation. Both work on the second
side by the lift comparison. The two ambient lifts are strongly regular
by `regular_lift`. Apply [`at_lifts`](ArchZProof.md) on each side, using
the chosen cochain of that presentation. After identifying pinnings, twist,
pairing, reciprocity maps and conjugated sections, the inner-form clause of
[the direct equivalence theorem](ArchEquivalenceProof.md) applies upstairs
with $\beta$ on **both** arguments. It allows the two cochains to differ.

If the first pair has no match, a match on the second side would give one
on the first. Thus `zero_of_no_match` makes both witnessed values zero.

The hypotheses include the downstairs equivalence and compatibility of
its conjugating element with the lifted one under the inclusion of
L-groups. The proof uses the given point transports and the equivalence
upstairs directly. It does not need to derive them from that inclusion.
