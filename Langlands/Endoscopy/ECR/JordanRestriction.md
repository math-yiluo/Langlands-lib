# Restriction on surviving blocks

`SignOccurrence.Retains` records the part of the restrictions in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §5.2, pp. 98–101](https://arxiv.org/abs/2410.13504v3) used for the distinguished element. The smaller parameter has empty paired part. Its good indices map injectively onto a specified subset of the original indices. The Weil bases and generator values agree, and the smaller lengths are specified on the original indices. This allows arbitrary reindexing, including for occurrences of equal blocks. It only compares characters on corresponding generators.

`Retains.rows` maps the smaller index multiset along the injection and then applies the equalities on each generator. Assuming also the indicated representation sign ratios, four lemmas produce `SignData.Step`.

* `paired` removes the entire non-good part and keeps all good indices. Its positive length follows from `paired_pos`.
* `two` removes two distinct indices over one base with equal character values. This covers both repeated blocks and the equal adjacent values of the second reduction. `Compatible.parity` gives the common parity of the two lengths.
* `one` removes a block of even length and value one.
* `shorten` uses `lower` to decrease one length greater than two by two. The values on all remaining indices are unchanged.

For each deletion the proof splits the selected index off the finite multiset before applying the entry map. For shortening, the two multisets away from that index agree by the update formula. These arguments isolate the effects of restriction from the existence of a smaller packet member and the computation of its representation sign.
