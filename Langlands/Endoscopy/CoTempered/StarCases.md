# The three cases in the induction for (⋆)

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.2.3, p. 125. We use the lengths \(d=2x+1\) and \(t=2y+1\). The step of one in the exponents becomes a step of two in the lengths.

`StarCaseData` records a scalar test `D` for the co-tempered situation. The first SL₂ length of the GL factor is one, and swapping the SL₂ factors makes the inducing parameter tempered. The multiset of blocks has standard dimension `D.factors.n`, computed by summing length times Weil dimension. These fields alone do not identify the blocks with the decomposition of the parameter, or `p₀` with its pairing. Those identifications belong to an application to packets.

For a multiset and generator values, `StarChain` gives a Weil class and a full progression from \(d\ge2\) to \(t\). Above \(d\), every term occurs once and has sign opposite to its predecessor. No block of this class and parity occurs above \(t\). The bottom multiplicity is `m`. For \(d=2\) we count the predecessor as present and give it value one, without adding a zero-length block to the multiset.

* In `CaseA` the predecessor is absent or has equal sign.
* In `CaseB` it is present with opposite sign and the bottom multiplicity is odd and greater than one.
* In `CaseC` it is present with opposite sign and the bottom multiplicity is even and greater than one.

`StarChainStatement` isolates the finite selection from the lemma. It assumes the derivative criterion from Theorem C.4.3 as encoded in `DerivativeSystem.Criterion` and the pairing comparison of Lemma 7.1.2. It starts with a block of length \(l\ge2\) for which multiplicity one implies a nonzero full derivative. It asks for a chain of the same class and parity with \(d\ge l\) satisfying one of the three cases. This form comes from choosing the largest length where the block fails to be a singleton with an opposite predecessor. It leaves the production of the initial block from a nonzero Jacquet constituent of a representation that is not almost supercuspidal as a separate input.
