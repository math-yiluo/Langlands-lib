# Matched local characters for the unitary auxiliary places

`LateCMFamilyStatement` gives a local construction for the tame part of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1(ii)(b), p. 237. Take a finite place with an unramified quadratic completion above it. Suppose the sum of the positive parent degrees is at most the lower residue cardinality plus one. Assign each parent a complex unit of square one as its sign.

There is one character of the upper multiplicative group for each line of each parent. Its restriction to the lower field is trivial at even valuations and equals the assigned sign at odd valuations. The characters are trivial on the first principal units, and evaluation at one common unit separates all of them, even across parents.

`Late.CMFamilyAt` records the matching with a `Late.Family` of tame lines having the specified parities. The Weil group upstairs is identified with the even-degree subgroup downstairs. The comparison uses the completion Weil map, respects the Galois projection after a change of closure, and relates geometric reciprocity upstairs to the lower projection by the norm. Pulling back each character by this reciprocity gives the matrix coefficient of the corresponding line. All labels are distinct, so every parent has an isolated occurrence.

This local strengthening of the distinctness in (ii)(b) comes from using a common numbering and the same tame cocycle in `LateLinesStatement` and `LateCMCharactersStatement`. It does not assert global cuspidal realization or transfer of packets.
