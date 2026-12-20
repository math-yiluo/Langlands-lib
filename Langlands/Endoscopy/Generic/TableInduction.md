# Genericity on a domain of local parameters

`Langlands.Endoscopy.Generic.TableInductionStatement` specializes the
nonarchimedean induction in AGIKMS, arXiv:2410.13504v3, Corollary D.1.3
(pp. 180–181), to `Classification.PacketTable`. This is a conditional
result with explicit local inputs. It does not construct the correspondence,
its endoscopic matching relations, or the character expansion data.

## Parameters and normalizations

Take a set $M$ of keys in a single table $B$. For each key $x$ in $M$,
`TablePackets` supplies a connected `ClassicalPacket`, requires `B.Presents x`
and identifies its full packet at the base Whittaker datum with `B.packet x`.
In particular the tempered condition on the original parameter class agrees
with triviality of the Arthur factor on all its blocks. The connected
packet includes the pairing at **every** Whittaker datum. On the source
side of both character identities the full packet is taken at the datum
under consideration. No constancy of that pairing under change of datum
is imposed.

At each tempered key and each such datum assume the following.

* At a singleton the group is trivial or there is table principal data
  with `PrincipalInput` and ECR1. These include the twisted general linear
  comparison and its local analytic hypotheses as in `ClassicalInduction`.
* If there is more than one member, take any connected sign whose image
  in the full component quotient is nonzero. There must be a `Choice`
  with the specified twist and embedding conditions and with both keys
  in $M$. Require `ProductECR` and `TableGerms` for this split. The latter
  includes the three branching and local symmetry conditions, and the
  germ, lattice, transfer and normalization inputs of `TableComparison`.
  It is quantified over proofs of admissibility and irreducibility of the
  external tensor products. Those properties are obtained independently.

The connected factors in `TablePackets.factors` are the packets at the
two chosen keys, transported along the parameter equalities. Thus their
full packets at the base data are the ones used in `B.endoscopic`.

## Meaning of the product identity

`tableStable` is the normalized sum of full character distributions at
component zero, retaining the Arthur shift. Each sum uses the inverse
`ECR.Kind.index` of its own group, including the factor $1/2$ for a full
even orthogonal row. Its restriction to tests supported in the identity
component gives `Spectrum.connectedValue`. The name records the use of
this sum in transfer, without imposing a separate assertion of stability.

`ProductECR` equates the source distribution at the given sign on every
allowed test to the tensor product of the two sums evaluated on any
matching Schwartz–Bruhat test supported on the product of identity
components. This is the distributional form used in Appendix D.3,
p. 183, here with the full group normalization of §1.6 (pp. 21–23).
It includes tests that are finite sums of pure tensors. For a single
matching tensor it gives `ECR2Statement`. The argument does not infer
this distributional hypothesis from a reading of §1.6 restricted to
single matching tensors. A matching sum need not come with separate
matching preimages for its terms.

## Conclusion and induction order

For every tempered key in $M$ and every datum there is exactly one generic
connected member, and its pairing is identically one. The induction uses
strict decrease of the standard dimension **on each side** of the split,
as in `Descent`. It makes no comparison between the cardinality of the
product packet and the original cardinality. Both sides have positive
degree by the sum and strict inequalities there. The argument requires
product transfer at the current nonsingleton key. In the setting of Remark
D.0.1 (p. 180) it cannot supply that identity during the proof of D.2.1.
No local intertwining relation occurs in these assumptions.
