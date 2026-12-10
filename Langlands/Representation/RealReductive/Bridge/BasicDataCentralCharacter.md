# Central characters of basic inducing data

Module `Langlands.Representation.RealReductive.Bridge.BasicDataCentralCharacter`.

For basic data `(P, δ, ν)` (`ParabolicPair.IsBasicData`) of a linear real reductive group, the
representation `δ` of `M = ⁰M_P` is irreducible and unitary
(`ParabolicPair.IsBasicData.isIrreducible` and `ParabolicPair.IsBasicData.isUnitary`, module
`Langlands.Representation.RealReductive.HilbertRepresentationIsometry`).

## Result

- `Langlands.RealReductive.ParabolicPair.IsBasicData.exists_centralCharacter h`: the centre of
  `M` acts on `δ` by a character `ωδ : Subgroup.center M →* ℂˣ`, that is
  `δ.action m x = ωδ m • x` for central `m`.

Proof. Each central `m` gives an operator `δ.action m` that commutes with every `δ.action g`.
By Schur's lemma for irreducible unitary representations
(`exists_eq_scalar_of_unitary_commute`, module
`Langlands.Representation.Archimedean.UnitaryCommutant`) it is a scalar `c m`. Scalars on the
nonzero space of `δ` are determined by their operators, so `c` is multiplicative with `c 1 = 1`,
and it is a homomorphism into `ℂˣ` (`MonoidHom.toHomUnits`).

This is the central character `ω_δ` of the inducing representation that appears in the formula
`ω(m exp H) = ω_δ(m) exp ν(H)` for the central character of `π_{δ,ν}` stated by
`BasicCentralCharacterStatement` (module
`Langlands.Representation.RealReductive.BasicCentralCharacterStatement`).
