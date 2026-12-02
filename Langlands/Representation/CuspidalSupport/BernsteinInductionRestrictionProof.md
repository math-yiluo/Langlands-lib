# Renard VI.7.3, Proposition: Bernstein decomposition, induction and restriction, proof

`Langlands.CuspidalSupport.bernsteinInductionRestriction` proves exactly
`BernsteinInductionRestrictionStatement.{uF, uV}` (module
`Langlands.Representation.CuspidalSupport.BernsteinInductionRestrictionStatement`),
with the field universe `uF` and the carrier universe `uV` independent and
arbitrary. [Statement](BernsteinInductionRestrictionStatement.md)

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.7.3,
Proposition, printed p.185 / PDF p.191.

## What is proved

For every nonarchimedean local field `F`, group scheme `G` over `F` with locally
compact nonarchimedean `G(F)` in the canonical topology `pointTopology`, torus
map `i`, cocharacter `ν`, standard family `family : BernsteinStandardFamily i ν`,
set of simple roots `J` with standard parabolic `P_J = M_J N_J`, and cuspidal
datum `a : BernsteinCuspidalDatum.{uF, max uF uV} i ν family` with class
`𝔱 = bernsteinInertialClass i ν family a`:

1. for every smooth representation `ρ` of `M_J(F)` with carrier in
   `Type (max uF uV)` that is *fibred over `𝔱`* (every irreducible subquotient
   of `ρ` is a subquotient of the normalized induction `i^{M_J}_{M_K}(σ)`,
   inside `M_J`, of some cuspidal datum `b = (M_K, σ)` with
   `K = leviIndex J I ⊆ J` and `IsBernsteinInertiaRelated i ν family a b`), the
   normalized induction `i_{P_J}^G(ρ)` (`normalizedInductionFunctor`) satisfies
   `bernsteinSaturatedBlockProperty i ν family 𝔱`;
2. for every smooth representation `V` of `G(F)` with carrier in
   `Type (max uF uV)` satisfying `bernsteinSaturatedBlockProperty i ν family 𝔱`,
   the normalized Jacquet module `r_{P_J}^G(V)` (`normalizedJacquetFunctor`) is
   fibred over `𝔱`.

No hypothesis is added to the statement: no admissibility, finite-length or
irreducibility premise on `ρ` or `V`. The statement's Markdown explains why
this formulation, for standard parabolics and with the fibre property
quantifying over cuspidal data of `G` with roots in `J`, is Renard's
proposition. Lean checks this proof with `propext`, `Classical.choice` and
`Quot.sound` only.

## Proof

The Lean term is one application:

```
bernsteinInductionRestriction_of_decomposition_and_characterization.{uF, uV}
  bernsteinDecomposition.{uF, max uF uV}
  bernsteinBlockCharacterization.{uF, uV}
```

- `bernsteinInductionRestriction_of_decomposition_and_characterization` (module
  `BernsteinInductionRestrictionAssembly`,
  [Markdown](BernsteinInductionRestrictionAssembly.md)) proves
  `BernsteinInductionRestrictionAssemblyStatement.{uF, uV}`, which is the
  implication
  `BernsteinDecompositionStatement.{uF, max uF uV} →
  BernsteinBlockCharacterizationStatement.{uF, uV} →
  BernsteinInductionRestrictionStatement.{uF, uV}`.
- `bernsteinDecomposition` (module `BernsteinDecompositionProof`,
  [Markdown](BernsteinDecompositionProof.md)) proves
  `BernsteinDecompositionStatement.{uF, uV}` for all universes, Renard VI.7.2,
  Theorem: the full Bernstein blocks, indexed by the inertial classes of the
  standard cuspidal data, decompose the category of smooth representations. It
  is used here at the carrier universe `max uF uV`, the universe the assembly
  asks for, since all representations in the target have carriers in
  `Type (max uF uV)`.
- `bernsteinBlockCharacterization` (module
  `BernsteinBlockCharacterizationProof`,
  [Markdown](BernsteinBlockCharacterizationProof.md)) proves
  `BernsteinBlockCharacterizationStatement.{uF, uV}`, Renard VI.7.2,
  Proposition: membership in the saturated block of a cuspidal datum `a` is
  equivalent to (i) embedding in, and (ii) being a subquotient of, a direct sum
  of inductions from the inertia block of `a`, and (iii) to the vanishing, in
  the Jacquet module along the standard parabolic of any cuspidal datum not
  inertially related to `a`, of that datum's representation as a subquotient.

So the term has exactly the type of the target statement.

### The route inside the assembly

The assembly composes published modules (details in their Markdown):

1. **Restriction (assertion 2).** `bernsteinLeviFibreProperty_of_blockCharacterization`
   (module `BernsteinInductionRestrictionReduction`) derives the fibre property
   of `r_{P_J}^G(V)` from the characterization (iii) in `G`. For an irreducible
   subquotient `τ` of `r_{P_J}^G(V)` it takes a cuspidal datum `b = (M_K, σ)`
   with `K ⊆ J` such that `τ` is a subquotient of the induction of `σ` inside
   `M_J` and `σ` is a quotient of the Jacquet module of `τ` along `M_K` inside
   `M_J`. Exactness of the inner Jacquet functor and Jacquet modules in stages
   place `σ` as a subquotient of `r_{P_K}^G(V)`, so (iii) relates `b` to `a`,
   and the induction containing `τ` is the required fibre witness.
2. **Uniqueness of inertial support.** Two inertial classes supporting the same
   irreducible representation would place it in two distinct blocks. The
   vanishing of Homs between distinct blocks, part of the category
   decomposition, then makes its identity zero, which is impossible for an
   irreducible representation.
3. **Induction (assertion 1).** `bernsteinInduction_mem_block_of_restriction`
   (module `BernsteinInductionFromRestriction`) uses the decomposition of the
   smooth category of `G` into blocks, normalized first adjointness
   (Frobenius reciprocity between `r_{P_J}^G` and `i_{P_J}^G`), restriction of
   block members into the fibre (step 1) and the case of irreducible fibred
   inputs (`bernsteinInduction_mem_block_of_irreducible_fibre`, by induction
   in stages `i_{P_J}^G ∘ i^{M_J}_{M_K} ≅ i_{P_K}^G`). It shows that the
   component of `i_{P_J}^G(ρ)` in every block other than that of `𝔱` is zero,
   for arbitrary smooth fibred `ρ`.

## Correspondence with Renard

Renard deduces both assertions directly from the characterizations of the
VI.7.2 Proposition, applied in `M` and in `G`. The implemented route uses the
characterization in `G` only, and replaces the characterization in `M` by the
explicit fibre property of the statement: assertion 2 follows from
characterization (iii) in `G` through Jacquet modules in stages, and
assertion 1 follows from the decomposition theorem of VI.7.2 in `G`, first
adjointness and assertion 2. Renard's formulation for an arbitrary parabolic
`P = MN` is related to the standard parabolics `P_J` by conjugation, as the
statement's Markdown explains.
