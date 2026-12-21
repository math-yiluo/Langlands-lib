# Proof of transfer of the marked summand

`goodPartLift` applies [the inducing occurrence lemma](GoodPartSourceProof.md) after deleting the other-type pairs in the inducing parameter. This selects $k$ independently of the standard module. For the given standard data at $k$, [the coefficient computation](GoodPartStandardProof.md) gives a nonzero coefficient of $T$ and a standard module of the larger inducing class. Uniqueness identifies both its multisegment and its tempered class, so this coefficient is at $\tau_0$.

Apply the inducing occurrence lemma again to the ambient parameters. Each smaller summand now gives an irreducible induced class. The exchange law supplies the equality of sums, and the occurrence correspondence identifies the labels in this equality with those used for character restriction. On the central square, both vertical multiplicity assertions follow from the splittings. Every nonzero ambient vertical coefficient supplies the required standard module shift by the same coefficient computation.

These facts give all inputs to [the highly non-tempered summand comparison](GoodPartHNTProof.md). Its matching of the induced class with the original mark transfers the actual isomorphism of representations. The other conclusions give the smaller standard module and the pairings, including the pairing at the tempered class.
