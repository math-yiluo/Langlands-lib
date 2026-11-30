# Coinduction of genuine representations to the covered Levi subgroup

This module carries out the induction step of Mezo's metaplectic tensor
product. Mezo induces a genuine representation of a subgroup
\(\widetilde M_{\rho''}\supseteq\widetilde Z\widetilde M^{n}\) of the
covered Levi subgroup \(\widetilde M\) to \(\widetilde M\). The module
does this for any subgroup containing the determinant-power subgroup
and any genuine smooth representation of it, and it states Mackey's
criterion for irreducibility. Producing Mezo's particular subgroup and
representation from Steps 1–3 is not part of this module.

## Generic genuine coinduction

\(G\) is a topological group, \(H\) an open subgroup of finite index,
\(A\) a commutative group, \(\iota\colon A\to G\) a homomorphism whose
image lies in \(H\) and in the centre of \(G\), and \(\varepsilon\) a
faithful character of \(A\).

- `genuineCoinduction H hH ι hι hcen ε τ` is the genuine smooth
  representation of \(G\) coinduced from a genuine smooth
  representation \(\tau\) of \(H\) (in the sense of `GenuineSmoothRep`,
  for the coefficient map \(\iota\) with codomain \(H\)). The
  representation is the coinduction `τ.coind H.subtype`, in which \(G\)
  acts by right translation (`genuineCoinduction_apply`). It is smooth
  by the Library's `BushnellKutzko.isSmooth_coind_of_finiteIndex`. It is
  genuine because \(\iota(a)\) is central: \(f(y\iota(a))=
  f(\iota(a)y)=\tau(\iota(a))f(y)=\varepsilon(a)f(y)\).
- `isIrreducible_genuineCoinduction`: if \(H\) is moreover normal,
  \(\tau\) is irreducible on a nonzero space, and no conjugate of
  \(\tau\) by an element outside \(H\) has a nonzero intertwining map to
  \(\tau\) (`Clifford.ConjugatesDisjoint H H le_rfl τ τ`), the genuine
  coinduction is irreducible. This is
  `isIrreducible_coind_of_conjugatesDisjoint` of the module
  `CoinductionIrreducible`.

## Subgroups of the covered Levi containing the determinant-power subgroup

Let \(\widetilde M\) be `leviPreimage B σ` for a block shape \(B\) and a
central two-cocycle \(\sigma\) on \(\mathrm{GL}_r(F)\), and
\(\widetilde M^{e}\) its subgroup `coveredLeviPowerSubgroup B e σ`.
Let \(K\) be a subgroup of \(\widetilde M\) containing
\(\widetilde M^{e}\).

- `normal_of_coveredLeviPowerSubgroup_le`: \(K\) is normal, since every
  commutator lies in \(\widetilde M^{e}\)
  (`commutatorElement_mem_coveredLeviPowerSubgroup`), hence in \(K\);
  the Library's `CommutatorTwistModel.normal_of_commutator_mem` then
  applies.
- `leviPreimageCoefficientInclusion_mem_center`: the coefficients are
  central in \(\widetilde M\), as they are central in the extension
  (`CentralTwoCocycle.inl_mem_center`).
- `leviPreimageCoefficientInclusion_mem_of_le`: the coefficients lie in
  \(K\), since they lie in \(\widetilde M^{e}\).
- Over a nonarchimedean local field with \(e\) nonzero in \(F\):
  `finiteIndex_of_coveredLeviPowerSubgroup_le` (from
  `coveredLeviPowerSubgroup_finiteIndex`) and, for the topology of an
  open local splitting \(D\), `isOpen_of_coveredLeviPowerSubgroup_le`
  (from `coveredLeviPowerOpenSubgroup`).

## The coinduction to the covered Levi

`coveredLeviCoinduction B e σ he D ε K hK τ` is `genuineCoinduction`
for \(H=K\) and the coefficient inclusion of \(\widetilde M\). It is a
genuine smooth representation of \(\widetilde M\).
`isIrreducible_coveredLeviCoinduction` states that it is irreducible
when \(\tau\) is irreducible on a nonzero space and
`Clifford.ConjugatesDisjoint K K le_rfl τ τ` holds. The normality of
\(K\) needed for that hypothesis is
`normal_of_coveredLeviPowerSubgroup_le`.

## Sources

Mezo, *Metaplectic tensor products for irreducible representations*,
Pacific J. Math. 215 (2004), 85–96,
[doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85).
In Step 3, printed pp. 89–90 (PDF pp. 6–7), \(\rho'\) is extended from
\(\widetilde Z\widetilde M^{n}\) to a subgroup
\(\widetilde M_{\rho''}\) on which the extension \(\rho''\) satisfies
Mackey's criterion, using that \(\widetilde M/\widetilde Z\widetilde
M^{n}\) is a finite abelian group. In Step 4, printed p. 92 (PDF p. 9),
Mackey's criterion ensures that the representation of \(\widetilde M\)
induced from \(\rho''\) is irreducible, and Mezo calls it the
metaplectic tensor product \(\otimes\rho_i\). With
\(K=\widetilde M_{\rho''}\) and \(\tau=\rho''\) (here \(e\) plays the
role of \(n\)), `coveredLeviCoinduction` realizes this induced
representation in the coinduction model. Mezo's induction is smooth
induction. For an open subgroup of finite index the module uses the
algebraic coinduction, which is smooth by the Library result cited
above, and does not compare it with smooth induction. The normality, finite
index and openness of \(K\) are derived from
\(\widetilde M^{e}\le K\). Mezo states the finiteness and abelianness
of \(\widetilde M/\widetilde Z\widetilde M^{n}\), from which normality
follows. The module does not construct \(\widetilde M_{\rho''}\) or
\(\rho''\). It does not prove Mezo's Lemma 4.2 or the later
independence statements.

J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts
in Mathematics 42, Springer, 1977,
[doi:10.1007/978-1-4684-9458-7](https://doi.org/10.1007/978-1-4684-9458-7),
§7.4, Proposition 23 and its Corollary for a normal subgroup, printed
pp. 59–60 (PDF pp. 67–68), for Mackey's criterion; the form used here
is the one proved in the module `CoinductionIrreducible`.
