# Tempered connected pairing from separate principal and endoscopic tests

`FactorPairingStatement` applies the two branches of the argument for
AGIKMS, arXiv:2410.13504v3, Corollary D.1.3 (pp. 180–181), to a
$p$-adic packet table. It is conditional on the local inputs below.
The principal calculation on each factor gives enough information for
the identity term in the endoscopic comparison of Appendix D.3.

Fix a set of keys of the table, connected packets `X` there, a tempered
key $x$ in the set, transfers `D` and a Whittaker datum on the connected
source group. Assume `D.ECR1` at $x$ and `PrincipalCalibration` for this
source datum. These are the character identity and the local data for
the principal calculation, respectively.

If the source packet has more than one member, further assume that for
every connected sign with nonzero class modulo the central relations,
the chosen ordered split has both keys in the set. Require the following
at that split.

* On each side assume `D.ECR1` and `PrincipalCalibration` for every
  Whittaker datum on its connected group.
* Assume `ProductECR` at the source datum with the chosen endoscopic
  transfer. This uses ECR2 on general matching product tests, as in
  `TableInduction`.
* Require `TableFactorInputs` for each proof of admissibility and
  irreducibility of the external products. This includes the three
  charts, the separate orbit and lattice inputs, and the local matching
  and normalization hypotheses in `FactorCalibration`.

At the source datum one obtains both `UnitMultiplicity` and `GenericAt`.
Each member has multiplicity at most one, exactly one member is generic,
and this member has component trace identically one. The result uses no
identity for local intertwining operators. In particular the product
identity at the current key remains a hypothesis in the nonsingleton
case, in keeping with Remark D.0.1.
