# Proof: the integral fixed-point theorem from its two inputs

The theorem `Langlands.Endoscopy.Weighted.integralFixedReduction.{u}` proves the Library
proposition `Langlands.Endoscopy.Weighted.IntegralFixedReductionStatement.{u}`, imported from
[`IntegralFixedReduction`](IntegralFixedReduction.md), in every universe `u`, with its
statement unchanged and no additional hypotheses.

```lean
theorem integralFixedReduction : IntegralFixedReductionStatement.{u}
```

The proposition says that `IntegralFixedStatement.{u}` (module `IntegralFixed`) follows from
two premises: `Langlands.Geometry.Building.FiniteFixedReductiveStatement.{u}`, the
field case (the neutral component of the fixed points of a finite group of order invertible
in the field, acting on a connected reductive group, is connected reductive), and
`IntegralFixedCosetStatement.{u}` (module `IntegralFixedCoset`), the statement on cosets of
the hyperspecial subgroup that are carried to themselves by the automorphism.

## Main step: `exists_reductive_neutralFixedModel`

The work is in the theorem `exists_reductive_neutralFixedModel`, stated over an arbitrary
Noetherian domain `R` with fraction field `K`. Its hypotheses are: the field-case premise;
a reductive model `M : IntegralModel R K G`; an automorphism `α : Aut G` with `α ^ m = 1`,
`0 < m` and `m` a unit of `R`; a homomorphism `f : M.Hom M α.asIso.hom` with `IsIso f.hom`;
and `i : D ⟶ G` with `IsConnectedFixed α i`. Its conclusion: there are a model
`N : IntegralModel R K D` and `e : N.Hom M i` with `IsReductive N.group`,
`IsClosedSubgroup e.hom`, and
`N.integralPoints = M.integralPoints.comap (rationalPoints.map i)`.

The proof runs as follows.

1. **The automorphism of the model.** Base change to `K` followed by conjugation with
   `M.genericIso` is a group homomorphism `Φ : Aut M.group →* Aut G`. It is injective by
   `IntegralModel.hom_eq_of_generic` (an endomorphism of a model over a domain is determined
   by its generic fibre). With `A := Aut.of (asIso f.hom)`, the relation `f.generic_comm`
   gives `Φ A = α`, so `A ^ m = 1` by injectivity.
2. **A cyclic action.** Let `Θ := ULift (Multiplicative (ZMod m))`. Since `A ^ m = 1`,
   `ZMod.lift` gives `θ : Θ →* Aut M.group` sending the generator `s` to `A`; `Θ` is cyclic
   of cardinality `m`, which is a unit of `R`.
3. **The fixed subgroup and its identity component.** The theorem
   `cyclicFixedSubgroupSmooth` gives a smooth closed subgroup `c : C ⟶ M.group` which
   represents the fixed points of `θ` (`IsFixedPointRepresentation θ c`). The theorem
   `RelativeIdentityComponent.smoothExistence` gives its relative identity component
   `n : N ⟶ C`: an open subgroup, smooth with geometrically connected fibres.
4. **Residue fibres.** For a point `x` of `Spec R`, the fixed-point property is transported
   along the base change to the residue field (the private lemma
   `isFixedPointRepresentation_baseChange_iso`), the order `m` stays invertible there, and
   the fibre of `M` is connected reductive (`IsReductive.isConnectedReductive_residueFiber`).
   The field-case premise then makes the identity component of the fixed group connected
   reductive, and `IsConnectedReductive.of_isOpenImmersion_range_eq_identitySet`, with
   `RelativeIdentityComponent.range_residueFiberInclusion`, carries this to the fibre of `N`.
5. **Reductivity and closedness.** The theorem `identityComponentClopen` (Conrad,
   *Reductive group schemes*, Proposition 3.1.3) turns the fibrewise statement into
   `IsReductive N` and shows that `n` is a closed immersion.
6. **The generic fibre.** The base change of `c` to `K`, composed with `M.genericIso`,
   represents `endomorphismFixedSubgroup α.asIso.hom`
   (`isFixedPointRepresentation_iff_endomorphismFixed` for the generator `s`). The hypothesis
   `IsConnectedFixed α i` exhibits `D` as a connected open subgroup of another representing
   group, and `isoOfIsRepresentedBy` identifies the two representing groups. The generic fibre
   of `N` and `D` are then two connected open subgroups of the generic fibre of `C`, the first
   also closed. The theorem `exists_iso_of_isOpenImmersion_of_connected` identifies them
   compatibly with the embeddings: an open subgroup of a group locally of finite type over a
   field is closed (`isClosedImmersion_of_isOpenImmersion_of_field`, from
   `fieldGroupOpenSubgroupClosed`), and both are the identity component
   (`IdentityComponent.isoOfIsOpenImmersion`).
7. **The model and its integral points.** `N` with this generic isomorphism is a model of `D`,
   and `n ≫ c` is a homomorphism of models over `i` which is a closed immersion. Its integral
   points are those of `M` pulled back along `i` by
   `IntegralModel.Hom.integralPoints_eq_comap`.

## The theorem

For a nonarchimedean local field `F` of characteristic zero, the hypothesis that the residue
characteristic is prime to `m` makes `m` a unit of the valuation ring
(`isUnit_natCast_of_coprime_residueChar`). Applying `exists_reductive_neutralFixedModel`
gives part (1) of `IntegralFixedStatement`; the coset premise, applied to the model and the
homomorphism just obtained, gives part (2).

## Sources

The argument follows Kaletha and Prasad, *Bruhat–Tits theory: a new approach*, §12.2 (the
integral model of the fixed points of a tame finite group action), and Gopal Prasad, *Finite
group actions on reductive groups and buildings and tamely-ramified descent in Bruhat–Tits
theory* (arXiv:1705.02906v5), for the field case. The Lean proof is organised around the
Library results named above rather than following either source line by line.
