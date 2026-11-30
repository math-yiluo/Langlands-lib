# Existence of the metaplectic tensor product

This module assembles Mezo's construction of the metaplectic tensor
product on the covered Levi subgroup from the steps formalized in the
modules `CoveredLeviCentralExtension` (Step 2), `MaximalExtension`
(Step 3), `CoinductionIrreducible` and `CoveredLeviCoinduction`
(Step 4). Because Step 3 involves choices, the result is an existence
statement.

## Scalar self-intertwiners

`HasScalarSelfIntertwiners ρ` states that every intertwining map from
\(\rho\) to itself is a scalar multiple of the identity. This is the
conclusion of Schur's lemma. For representations of arbitrary dimension
it is used here as a hypothesis; for an admissible irreducible
representation of a topological group it is the Library's
`admissibleSchur_scalarEndomorphism`.

## The generic statement

`exists_irreducible_genuineCoinduction`. The setting is a topological
group \(G\), an open normal subgroup \(N\) of finite index containing
every commutator of \(G\), a commutative group \(A\) with a homomorphism
\(\iota\colon A\to G\) whose image lies in \(N\) and in the centre of
\(G\), and a faithful character \(\varepsilon\) of \(A\). Let \(\rho\)
be an irreducible genuine smooth representation of \(N\) on a nonzero
space, with `HasScalarSelfIntertwiners`. Then there are:

- a subgroup \(K\supseteq N\);
- a representation \(\sigma\) of \(K\) on the space of \(\rho\), smooth
  and genuine for the coefficient map \(\iota\) with codomain \(K\);

such that \(\sigma\) restricts to \(\rho\) on \(N\), \(\sigma\) is
irreducible, and the genuine coinduction of \(\sigma\) to \(G\)
(`genuineCoinduction`) is irreducible.

The proof applies `exists_maximal_extension` to \(\rho\). The extension
\(\sigma\) is smooth because its restriction to the open subgroup \(N\)
is \(\rho\) (`isSmooth_of_isSmooth_comp_inclusion`). It is genuine
because the coefficients lie in \(N\) and act there through \(\rho\).
The subgroup \(K\) is normal (the Library's
`CommutatorTwistModel.normal_of_commutator_mem`), has finite
index and is open, so `isIrreducible_genuineCoinduction` applies with
the disjointness given by `conjugatesDisjoint_of_mackeyDisjoint`.

## The covered Levi subgroup

`exists_irreducible_coveredLeviCoinduction`. Let \(F\) be a
nonarchimedean local field, \(e\) nonzero in \(F\), \(\sigma\) a central
two-cocycle on \(\mathrm{GL}_r(F)\) with values in \(A\), \(D\) an open
local splitting giving the topology, \(B\) a block shape and
\(\varepsilon\) a faithful character of \(A\). Let
\(\omega\colon\widetilde Z\to\mathbb C^\times\) be a character of the
centre of the cover and \(\tau\) an irreducible genuine smooth
representation of the determinant-power subgroup
\(\widetilde M^{e}\) on a nonzero space, with scalar self-intertwiners,
on which \(\widetilde Z\cap\widetilde M^{e}\) acts through \(\omega\)
(`CentralCharacterCompatible`). Write \(\rho'\) for
`coveredLeviCentralExtension` of \(\tau\) by \(\omega\) to
\(\widetilde Z\widetilde M^{e}\). Then there are a subgroup
\(K\supseteq\widetilde Z\widetilde M^{e}\) and a smooth genuine
representation \(\rho''\) of \(K\) on the space of \(\rho'\) such that
\(\rho''\) restricts to \(\rho'\), is irreducible, and
`coveredLeviCoinduction` of \(\rho''\) is irreducible.

The proof applies the generic statement to
\(N=\widetilde Z\widetilde M^{e}\). It is open and of finite index
(`isOpen_coveredLeviCenterPowerSubgroup`,
`coveredLeviCenterPowerSubgroup_finiteIndex`) and contains every
commutator (`commutatorElement_mem_coveredLeviPowerSubgroup`). It
contains the central coefficients
(`leviPreimageCoefficientInclusion_mem_center`). The representation
\(\rho'\) is irreducible by `isIrreducible_coveredLeviCentralExtension_iff`.
Its self-intertwiners are self-intertwiners of \(\tau\), through the
restriction formula `coveredLeviCentralExtension_power`, hence scalar.

## Sources

Mezo, *Metaplectic tensor products for irreducible representations*,
Pacific J. Math. 215 (2004), 85–96,
[doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85),
§4, Steps 2–4, printed pp. 89–92 (PDF pp. 6–9). In Step 2, printed
p. 89, the tensor product \(\otimes\rho'_i\) of the constituents
\(\rho'_i\) of Step 1, a representation of \(\widetilde M^{n}\), is
extended by \(\omega\) to a representation \(\rho'\) of
\(\widetilde Z\widetilde M^{n}\). This group can be strictly larger than
\(\widetilde M^{n}\), as Mezo's rank-two example on the same page
shows. In Step 3, printed pp. 89–92, \(\rho'\) is extended to a
representation \(\rho''\) of a subgroup
\(\widetilde M_{\rho''}\supseteq\widetilde Z\widetilde M^{n}\) on which
Mackey's criterion holds. In Step 4, printed p. 92, the representation
of \(\widetilde M\) induced from \(\rho''\) is irreducible, and Mezo
calls it the metaplectic tensor product \(\otimes\rho_i\). The second
theorem states the existence of such \(K\) and \(\rho''\) and the
irreducibility of the induced representation, with \(e\) in the role of
\(n\), \(\tau\) in the role of \(\otimes\rho'_i\), and
`coveredLeviCentralExtension` of \(\tau\) by \(\omega\) in the role of
\(\rho'\). The following points are derived or differ from the source.

- The input \(\tau\) is a representation of the determinant-power
  subgroup, standing for Mezo's tensor product of the constituents
  \(\rho'_i\) of Step 1. The module does not construct it from the
  block representations \(\rho_i\); for tensors of block
  representations, `coveredLeviPowerTensor` and
  `coveredLeviPowerTensor_compatible_iff` give the compatibility in
  block form.
- Irreducibility and scalar self-intertwiners of \(\tau\) are
  hypotheses. In Mezo the constituents \(\rho'_i\) are irreducible and
  Schur's lemma is applied to the representations in Step 3; for an
  admissible irreducible \(\tau\) the scalar property is the
  Library's `admissibleSchur_scalarEndomorphism`.
- The induction is the algebraic coinduction from an open subgroup of
  finite index. Its comparison with Mezo's smooth induction is not
  formalized.
- The module proves only that some \(K\) and some \(\rho''\) exist. In
  Mezo, Lemma 4.1 (ii)–(iii), printed pp. 91–92, describes the
  extensions of \(\rho'\) to a fixed subgroup
  \(\widetilde H\supseteq\widetilde Z\widetilde M^{n}\): for one
  extension \(\pi\), every extension has the form \(\chi\pi\) with
  \(\chi\) a character of \(\widetilde H\) trivial on
  \(\widetilde Z\widetilde M^{n}\), and \(\chi\pi\) is inequivalent to
  \(\pi\) unless \(\chi\) is trivial. This module neither uses nor
  proves that description. Mezo's Lemma 4.2, printed
  pp. 92–93, on the independence of the induced representation from
  the choices, and the later independence statements of §4 are not
  formalized here.
