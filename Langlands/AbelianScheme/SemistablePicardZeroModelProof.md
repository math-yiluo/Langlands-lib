# The `Pic⁰` model theorem for semistable curves over a DVR

`Langlands.AbelianScheme.semistablePicardZeroModel` proves
`Langlands.AbelianScheme.SemistablePicardZeroModelStatement`.

Let `V` be a discrete valuation ring and `x : X ⟶ Spec V` a semistable curve
(`IsSemistableCurve x`). Then there is a commutative group scheme `G` over `Spec V` with
smooth, separated and quasi-compact structure morphism with the following property. Let `k`
be a field, `t : Spec k ⟶ Spec V` a morphism and `Y` the fibre of `x` over `t`, given by a
pullback square with `j : Y ⟶ X` and `y : Y ⟶ Spec k`. Then the base change of `G` along `t`
is the identity component of the Picard scheme of `y` (`IsPicardIdentityComponent y`).

## Proof

The theorem applies two Library theorems:

- `semistablePicardZeroModelReduction`
  (`Langlands/AbelianScheme/SemistablePicardZeroModelReduction.lean`) proves the implication
  `SemistablePicardZeroOpenSubgroupStatement.{u} → SemistablePicardZeroModelStatement.{u}`.
  Its proof takes `G` to be the open subgroup of `Pic_{X/V}` given by the hypothesis. It
  base-changes that subgroup to each fibre, maps it into the Picard scheme of the fibre by
  an open immersion that is a group homomorphism, and identifies it with the identity
  component there. This uses connectedness and smoothness over the field. The Picard
  scheme of the fibre exists by
  `Langlands.AlgebraicGeometry.Picard.fieldPicardFunctorRepresentability`.
- `semistablePicardZeroOpenSubgroup`
  (`Langlands/AbelianScheme/SemistablePicardZeroOpenSubgroupProof.lean`) proves
  `SemistablePicardZeroOpenSubgroupStatement`. For each semistable curve `x`, it gives a
  commutative group scheme over `Spec V` with smooth, separated, quasi-compact and
  geometrically connected structure morphism. It also gives an open immersion into
  `Pic_{X/V}` (`AlgebraicGeometry.picardFunctor x`) that is a group homomorphism on
  `T`-points for every `V`-scheme `T`.

The term `semistablePicardZeroModelReduction semistablePicardZeroOpenSubgroup` is the proof.

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page `p + 7`):

- §9.4, Theorem 1 (Deligne; printed p. 259): for a semi-stable curve `X → S`, `Pic⁰_{X/S}`
  is a smooth separated `S`-scheme, represented by an open subspace of `Pic_{X/S}`;
- §8.4, after Theorem 3 (printed p. 233): `Pic⁰_{X/S}` consists of the elements of
  `Pic_{X/S}` whose restrictions to all fibres lie in the identity components of the Picard
  schemes of the fibres;
- §8.2, Theorem 3 (Murre, Oort; printed p. 211): the Picard functor of a proper scheme over
  a field is represented by a separated scheme locally of finite type.

The statement is Theorem 9.4/1 over the spectrum of a discrete valuation ring, in the
fibrewise form of §8.4. The source proves Theorem 9.4/1 on printed pp. 259–262 with
étale-local representability (§9.3, Theorem 7) and a canonical ample line bundle. The
Library proof of the open-subgroup form takes a different route, described in
`Langlands/AbelianScheme/SemistablePicardZeroOpenSubgroupProof.md`. It builds a separated
smooth group algebraic space and applies §6.6, Corollary 3 (printed p. 164) over the
discrete valuation ring. Quasi-compactness of `G` is part of the open-subgroup form. The
fibrewise identification is the formal argument in the reduction module.
