# The supercuspidal stratum upper bound: proof

`Langlands.Henniart.supercuspidalStratumUpperBound` proves
`Langlands.Henniart.SupercuspidalStratumUpperBoundStatement` at its universe parameters
`uK` and `uV`: for every prime `p`, every `K : PadicField p` and all `k s f : ℕ`, the
refined orbit stratum `Numerical.supercuspidalRefinedStratum K k s f` has `encard` at most
`Numerical.polarPartCount q (k + 1) f s`, where `q` is
`K.canonicalTopologicalData.residueCardinality`.

## The proof

The proof is a single application of
`Langlands.Henniart.UpperBoundReduction.supercuspidalStratumUpperBoundReduction`, which
proves `Langlands.Henniart.SupercuspidalStratumUpperBoundReductionStatement`: the four
Bushnell–Kutzko statements below imply the upper bound. Its arguments are the Library's
proofs of these statements:

- A1, `Langlands.BushnellKutzko.supercuspidalClassMaximalType`, proving
  `SupercuspidalClassMaximalTypeStatement`: every supercuspidal class contains a maximal
  simple type of positive level or of level zero;
- A2, `Langlands.BushnellKutzko.supercuspidalClassTypeInvariants`, proving
  `SupercuspidalClassTypeInvariantsStatement`: the torsion number and Swan exponent of a
  class are determined by the level and parameter of a contained type;
- A3, `Langlands.BushnellKutzko.supercuspidalClassConjugateTypeTwist`, proving
  `SupercuspidalClassConjugateTypeTwistStatement`: classes containing conjugate types are
  unramified twists of each other;
- Q3, `Langlands.BushnellKutzko.glMaximalSimpleTypeLabelBound`, proving
  `GLMaximalSimpleTypeLabelBoundStatement`: maximal simple types have labels in the
  extended or degenerate label sets, and equal labels give conjugate types.

The reduction statement has a third universe parameter `uT`, the universe of the carrier
of the types. The proof instantiates it at `0` in the reduction and in A1, A2 and A3, and
uses Q3 at field universe `uK` and type universe `0`. The field universe `uK` and the
supercuspidal representation carrier universe `uV` remain independent, as in
`SupercuspidalStratumUpperBoundStatement`.

The counting argument is described in the
[reduction proof](HenniartGLUpperBoundReductionProof.md). It implements Remark `rem:upper`
of *The numerical local Langlands correspondence for GL_n: counts on the two sides and the
recommended route of proof* (`operator-numerical-llc-route-2026-11-16`,
`numerical-LLC-route.tex`, lines 584–593, SHA-256
`b57ba9428a0d664d0c6beed75bbc2a2d0d73638718a8080c2f913b75acbbb3c8`).
