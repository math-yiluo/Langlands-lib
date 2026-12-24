# Nonsingleton classical packets from the two factor multiplicities

`FactorStepStatement` is a conditional form of the nonsingleton
argument of AGIKMS, arXiv:2410.13504v3, Theorem D.1.2 (p. 180) and
Appendix D.3 (pp. 182–187), for the connected classical packets of a
$p$-adic packet table. The input on each side is the total Whittaker
multiplicity. This suffices because the component characters in these
packets have value one at the identity.

Fix a set of keys with connected packets `X`, a tempered key $x$ in the
set and a Whittaker datum on its group. Suppose its packet has more than
one member and each representation admits at most one independent
functional at this datum. For each connected sign with nonzero class
modulo the central relations require the following.

* There is a transfer and a choice of ordered split with both keys in
  the set. At each side key, if tempered, assume `AllUnit`. For every
  Whittaker datum on that side each representation has multiplicity at
  most one and exactly one member admits a nonzero functional.
* `ProductECR` holds at the source datum and this split. As in
  `TableInduction`, this is the distributional identity on matching
  product tests, including sums of tensors.
* For each proof of admissibility and irreducibility of the external
  products, `TableFactorInputs` holds. This requires three `TableChart`s
  and `FactorCalibration` on coordinates realizing these charts. In
  particular the Lie and group transfer hypotheses, regular slices and
  Whittaker lattices of `FactorCalibration` are still required.

Then the source satisfies `GenericAt` at the given datum. There is a
unique generic member and its entire component trace is one. The result
uses neither a principal identity on the source nor any local
intertwining relation. A lower strong pairing assertion together with
individual multiplicity bounds implies the `AllUnit` assumption by
forgetting the pairing values.
