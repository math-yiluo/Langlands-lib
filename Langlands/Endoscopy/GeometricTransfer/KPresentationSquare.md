# Comparison with the pairing of a character presentation

The real pairings in Mœglin–Waldspurger I.2.3 and I.4.13 enter both the joint factor and its change under variation of the dual data. This calculation compares the continuous pairing on a complex of tori with the locally constant pairing used for variations coming from a presentation of the character group.

For a surjection $r:M\to B$ of character groups, `Presentation.arrow` uses the inclusion $\ker r\hookrightarrow M$ as character map. Its geometric complex is the presentation complex. On the dual side `continuousMap` retains both coordinates and deduces coordinatewise continuity from local constancy.

`restrict_one` uses connectedness of $\mathbb C^\times$ to identify the cocycle on complex units with its value at the identity, which is trivial by the cocycle rule. For finite free lattices `pair_continuous` uses the same phase logarithms and integral forms in both evaluations. The contraction with this trivial restriction is one, so the evaluations agree on cycles. `pull` takes a locally constant dual cycle back along an equivariant square with target the presentation. `natural` combines the comparison with `Arrow.Square.natural` to give adjointness for this map and the forward geometric map.
