# Specialization of real cocharacters of integral split tori

`IntegralTorusData.realCocharacterSpecialization` is the scalar extension
of the specialization equivalence of the cocharacter lattices of a split
integral torus. It preserves evaluation under the corresponding
specialization of characters.

For two split integral tori in one model, a factorization between their
generic fibre maps extends to an integral factorization. The morphism
between the split tori is lifted using base change on their character
lattices. Generic-fibre rigidity verifies its composite with the ambient
inclusion. Specialization of real cocharacters commutes with the induced
map of the two tori, as follows by base change on pure tensors and
linearity.

The common model is an integral model over a domain \(R\) with specified
fraction field \(K\). The specialization results also assume that \(R\)
is local; the integral factorization `exists_integralFactor` does not use
this hypothesis.

The real pairing, its naturality and the integral factorization follow
from the Library's maps of split-torus lattices and from generic-fibre
rigidity. The lattice context is the standard model of a split torus,
whose coordinate ring is the group ring of the character lattice, as in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Definition
B.2.1, printed p. 654. The same split group-ring construction appears in
the proof of Proposition 12.2.4, printed p. 443.
