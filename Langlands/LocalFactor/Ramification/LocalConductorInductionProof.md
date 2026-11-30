# Proof of finite conductor induction in positive characteristic

This module proves the published proposition
`Langlands.Ramification.Local.PositiveCharFiniteConductorInductionStatement`
of `Langlands.LocalFactor.Ramification.LocalConductorInductionStatement`. The
final theorem is

```lean
theorem Langlands.Ramification.Local.positiveCharFiniteConductorInduction :
    PositiveCharFiniteConductorInductionStatement.{uK, uE, uL, uA, uV}
```

The five universe levels are arbitrary and independent. The proof adds no
hypothesis to those of the statement.

In the statement's notation, `K` is a nonarchimedean local field, `E` and `L`
are finite over `K` with `K → E → L` a scalar tower and `L/K` Galois, and `S`
and `T` supply the local-field structures of `E` and `L`. Write
\(G=\operatorname{Gal}(L/K)\) and \(H=\operatorname{Gal}(L/E)\), and let
\(\varphi=\)`AlgEquiv.restrictScalarsHom K : H →* G`. The theorem gives a
natural number \(\delta\) with
`differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ` and, for every
finite-dimensional representation \(\rho\) of \(H\) over a field \(A\), with
\(\rho^\uparrow=\)`Representation.coind φ ρ`,

\[
a_K(\rho^\uparrow)=f\bigl(a_E(\rho)+\delta\dim V\bigr),\qquad
\operatorname{sw}_K(\rho^\uparrow)=f\bigl(\operatorname{sw}_E(\rho)+(\delta+1-e)\dim V\bigr),
\]

where \(e\) and \(f\) are `localRamificationFactor K E` and
`localResidueDegree K E`.

The statement's hypotheses `Fact p.Prime`, `CharP K p` and `ringChar A ≠ p`
are introduced but not used. The auxiliary theorem
`finite_local_conductor_induction` proves the conclusion for every
nonarchimedean local field `K` and every coefficient field `A`; the final
theorem introduces the statement's binders and applies it.

## Route

Serre proves the Artin formula with characters, by restricting the Artin
character to \(H\) and applying Frobenius reciprocity. This proof uses no
characters and works for every coefficient field. It starts from the
Library's definition of the conductors as weighted sums of codimensions of
fixed spaces (Serre VI §2, Proposition 2 and Corollary 1') and needs four
facts.

1. The lower groups of \(H\) acting on `T.Integers` are the preimages
   \(\varphi^{-1}(G_i)\) of those of \(G\). So \(H_i\) corresponds to
   \(\varphi(H)\cap G_i\) (Serre IV §1, Proposition 2).
2. At a cutoff \(N\) with \(G_N=1\),
   \[
   |H_0|\,\delta=\sum_{i<N}\bigl(|G_i|-|H_i|\bigr),\qquad |G_0|=e\,|H_0| .
   \]
   The first identity is the difference of Hilbert's formulas for \(L/K\) and
   \(L/E\) together with transitivity of the different (Serre IV §1,
   Proposition 4, and III §4, Proposition 8).
3. For a normal subgroup \(N\) of \(G\),
   \(\dim(\rho^\uparrow)^{N}=[G:\varphi(H)N]\,\dim V^{\varphi^{-1}N}\).
4. \([G:\varphi(H)]=[E:K]=ef\) and \([G:\varphi(H)G_i]\,|G_i|=[G:\varphi(H)]\,|H_i|\).

## Lower groups of the subgroup

The lower groups are `Langlands.Ramification.Local.lowerRamificationGroup T K i`
for \(G\) and `lowerRamificationGroup T E i` for \(H\), both defined by the
action on the same ring `T.Integers`. An element lies in \(G_i\) exactly when
it moves every integer by an element of \(\mathfrak m_L^{i+1}\).

- `lower_comap_restrictScalars` proves `(G_i).comap φ = H_i` by definitional
  unfolding: \(\sigma\) and \(\varphi(\sigma)\) act by the same map on `L`.
- `card_range_inf_lower` deduces `Nat.card (φ.range ⊓ G_i) = Nat.card H_i`
  from injectivity of \(\varphi\) (Mathlib's
  `AlgEquiv.restrictScalarsHom_injective`).
- `intrinsicLower_eq_local` identifies
  `FontaineWintenberger.lowerRamificationGroup G (maximalIdeal T.Integers) i`,
  for the action `integerAction T K`, with `lowerRamificationGroup T K i`.
  Both are defined by the same membership condition.

## The different and inertia (section `Arithmetic`)

`finite_local_different_and_inertia` proves the two identities of fact 2 and
the expression of the different as a power, for the integer rings
`𝒪[K] → S.Integers → T.Integers`. It installs the local-field structures of
`S` and `T` and builds the hypotheses of the Fontaine–Wintenberger theorems.

- The field maps `K → E`, `K → L` and `E → L` are continuous for the module
  topologies. `Langlands.LocalField.valuativeExtension_of_continuous` makes
  the valuative relation of `L` extend that of `E`, so `E → L` restricts to
  the integer rings. `Langlands.ClassFieldTheory.Local.localIntegerAlgebra_finite`
  shows that the three integer algebras are finite. The scalar tower on the
  integer rings comes from the tower of fields.
- `suppliedIntegers_henselian` proves that the valuation ring of a
  nonarchimedean local field is a Henselian local ring. It gives the field
  the uniform structure of its additive group. Then Mathlib's instance
  `IsAdicComplete 𝓂[K] 𝒪[K]` of `Mathlib.NumberTheory.LocalField.Basic` and
  `IsAdicComplete.henselianRing` make the valuation ring Henselian.
- The integer rings have the fields as fraction fields. Separability of
  `FractionRing 𝒪[K] → FractionRing T.Integers` comes from
  `Langlands.CommutativeAlgebra.TameDifferent.isSeparable_fractionRing`, and
  that of `FractionRing 𝒪[K] → FractionRing S.Integers` from the tower.
- `IsGaloisGroup.of_isFractionRing` gives the Galois-group structures of \(G\)
  over `𝒪[K]` and of \(H\) over `S.Integers` on `T.Integers`. Transport
  along the isomorphism \(H\simeq\varphi(H)\) gives that of the subgroup
  `φ.range` of \(G\).

The exponent is
`δ = (emultiplicity (maximalIdeal S.Integers) (differentIdeal 𝒪[K] S.Integers)).toNat`.
`FontaineWintenberger.ideal_eq_pow_emultiplicity` proves that the nonzero
different (Mathlib's `differentIdeal_ne_bot`) is the \(\delta\)-th power of the
maximal ideal.

`FontaineWintenberger.subextension_different_order_mul_inertia_eq_lower_sum`,
applied to \(G\) and `φ.range`, gives
\(|\varphi(H)\cap G_0|\,\delta=\sum_{i<N}(|G_i|-|\varphi(H)\cap G_i|)\) in `ℝ`.
The identifications above turn it into the first identity over `ℚ`.

`FontaineWintenberger.card_inertia_div_card_subgroup_inertia` gives
\(|G_0|/|\varphi(H)\cap G_0|\) as the ramification index
`(maximalIdeal S.Integers).ramificationIdx 𝒪[K]`. This ramification index
equals `localRamificationFactor K E`: both degree formulas
`FontaineWintenberger.local_ramificationIdx_mul_residueDegree_eq_finrank` and
`Langlands.ClassFieldTheory.Local.localRamificationFactor_mul_residueDegree`
give \([E:K]\) with the same residue degree, which is positive.

## Conductors as finite sums (section `ConductorSums`)

For a subfield `F` of the tower and a finite-dimensional representation of
`L ≃ₐ[F] L` over a field \(A\):

- `local_artin_eq_sum` rewrites `artinConductor T F ρ` as the finite sum over
  \(i<N\) of
  \(\frac{|G_i|}{|G_0|}\bigl(\dim V-\dim V^{G_i}\bigr)\), when the lower groups
  vanish from \(N\) on. The summands beyond \(N\) vanish by
  `Langlands.Ramification.conductorTerm_eq_zero`.
- `local_artin_eq_tame_add_swan` writes the Artin conductor as
  \(\dim V-\dim V^{G_0}\) plus the Swan conductor, from
  `Langlands.Ramification.artinConductor_eq_tame_add_swan`.

## Coinduction (section `Coinduction`)

- `card_range`: \(|\varphi(H)|=|H|\).
- `coind_index_mul_card`: \([G:\varphi(H)G_i]\,|G_i|=[G:\varphi(H)]\,|H_i|\).
  The index of \(H_i=\varphi^{-1}(G_i)\) in \(H\) times
  \([G:\varphi(H)G_i]\) is \([G:G_i]\) (Mathlib's `Subgroup.index_comap` and
  `Subgroup.relIndex_sup_right`). Multiplying by \(|G_i|\) and comparing with
  \(|G|=[G:\varphi(H)]\,|H|\) and \(|H|=[H:H_i]\,|H_i|\) gives the identity.
- `coind_finrank`: \(\dim\rho^\uparrow=[G:\varphi(H)]\dim V\). This is
  `Langlands.InducedFixedVectors.finrank_fixedVectors_coind` for the trivial
  subgroup, using injectivity of \(\varphi\).
- `coind_fixed_finrank`:
  \(\dim(\rho^\uparrow)^{G_i}=[G:\varphi(H)G_i]\dim V^{H_i}\), the same theorem
  for the normal subgroup \(G_i\) with `lower_comap_restrictScalars`.
- `range_index_eq_finrank`: \([G:\varphi(H)]=[E:K]\), from
  \(|G|=[L:K]\), \(|H|=[L:E]\) (`IsGalois.card_aut_eq_finrank`, with `L/E`
  Galois) and the tower law.

## Assembly

`finite_local_conductor_induction` takes a cutoff \(N\) with \(G_i=1\) for
\(i\ge N\) (`Langlands.Ramification.Local.exists_lowerRamificationGroup_eq_bot`).
Then also \(H_i=1\) for \(i\ge N\). From \([G:\varphi(H)]=ef\) and
\(|G_0|=e|H_0|\) it gets
\[
\frac{[G:\varphi(H)]}{|G_0|}=\frac{f}{|H_0|},\qquad [G:\varphi(H)G_0]=f .
\]
With fact 4, the \(i\)-th Artin summand of \(\rho^\uparrow\) is
\[
\frac{|G_i|}{|G_0|}\bigl(\dim\rho^\uparrow-\dim(\rho^\uparrow)^{G_i}\bigr)
 = f\,\frac{|H_i|}{|H_0|}\bigl(\dim V-\dim V^{H_i}\bigr)
   +\frac{f}{|H_0|}\dim V\,\bigl(|G_i|-|H_i|\bigr).
\]
Summing over \(i<N\) and using the different identity
\(\sum_{i<N}(|G_i|-|H_i|)=|H_0|\delta\) gives
\(a_K(\rho^\uparrow)=f(a_E(\rho)+\delta\dim V)\).

At \(i=0\), \(\dim\rho^\uparrow=ef\dim V\) and
\(\dim(\rho^\uparrow)^{G_0}=f\dim V^{H_0}\). Subtracting the inertia
codimensions
\(a_K(\rho^\uparrow)-\operatorname{sw}_K(\rho^\uparrow)=ef\dim V-f\dim V^{H_0}\)
and \(a_E(\rho)-\operatorname{sw}_E(\rho)=\dim V-\dim V^{H_0}\) from the Artin
formula gives
\(\operatorname{sw}_K(\rho^\uparrow)=f(\operatorname{sw}_E(\rho)+(\delta+1-e)\dim V)\),
an identity verified by `linear_combination`.

## Imports

- `Langlands.LocalFactor.Ramification.LocalConductorInductionStatement`: the
  target.
- `Langlands.LocalFactor.Ramification.LocalGalois`: the action of the Galois
  groups on `T.Integers`, their lower groups and the conductors.
- `Langlands.LocalFactor.Ramification.InductionProof`: the fixed-space count
  `Langlands.InducedFixedVectors.finrank_fixedVectors_coind` and
  `Langlands.InducedFixedVectors.fixedVectors_bot`.
- `FontaineWintenberger.Ramification.Different.Subextension` and
  `FontaineWintenberger.Ramification.Different.TraceIdeal`: the different and
  inertia identities and `FontaineWintenberger.ideal_eq_pow_emultiplicity`.
- `Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension`: the local
  integer algebras, their finiteness and the degree formula.
- `Langlands.CommutativeAlgebra.TameDifferent`: separability of the fraction
  fields.
- `Langlands.LocalField.SuppliedPadicExtension`:
  `Langlands.LocalField.valuativeExtension_of_continuous`.

## Sources

Jean-Pierre Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer,
1979, literature ID `serre-1979-local-fields`:

- VI §2, Proposition 4 and its Corollary, pp. 101–102: the induction formula
  for Artin conductors. The derivation of the stated form, and of the Swan
  formula, is explained in
  [the statement's page](LocalConductorInductionStatement.md).
- VI §2, Proposition 2 and Corollary 1', pp. 100–101: the Artin conductor as a
  weighted sum of fixed-space codimensions.
- IV §1, Propositions 2 and 4, pp. 62 and 64: \(H_i=G_i\cap H\) and Hilbert's
  formula for the different.
- III §4, Proposition 8, p. 51: transitivity of the different.
- II §2, Proposition 3 and its Corollaries, p. 29: \([E:K]=ef\).
