# Renard VI.7.2, Proposition: characterizations of a Bernstein block, proof

`Langlands.CuspidalSupport.bernsteinBlockCharacterization` proves exactly
`BernsteinBlockCharacterizationStatement.{uF, uV}` (module
`Langlands.Representation.CuspidalSupport.BernsteinBlockCharacterizationStatement`),
with the field universe `uF` and the carrier universe `uV` independent and
arbitrary. [Statement](BernsteinBlockCharacterizationStatement.md)

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.7.2,
Proposition, printed p.184 / PDF p.190, with its proof on printed pp.184–185 /
PDF pp.190–191.

## What is proved

For every nonarchimedean local field `F`, group scheme `G` over `F` with locally
compact nonarchimedean `G(F)`, torus map `i`, cocharacter `ν`, standard family
`family : BernsteinStandardFamily i ν` and cuspidal datum
`a = (M, ρ) : BernsteinCuspidalDatum.{uF, max uF uV} i ν family`, with standard
parabolic `P = MN`, and for every smooth representation `V` of `G(F)` with
carrier in `Type (max uF uV)`, the membership
`bernsteinSaturatedBlockProperty i ν family (bernsteinInertialClass i ν family a) V`
is equivalent to each of:

- (i) `V` is a subrepresentation (`SmoothRep.IsSubrepresentation`) of a direct
  sum `⊕_k i_P^G(τ_k)` indexed by some `κ : Type (max uF uV)`, with every `τ_k`
  in `rationalInertiaBlockProperty M ρ`;
- (ii) `V` is a subquotient (`SmoothRep.IsSubquotient`) of such a sum;
- (iii) for every cuspidal datum `b = (L, σ)` with
  `¬ IsBernsteinInertiaRelated i ν family a b`, the representation `σ` on the
  literal standard Levi is not a subquotient of the normalized Jacquet module
  `r_Q^G(V)` along the standard parabolic `Q = LU` of `b`.

The statement's Markdown explains why (iii) is Renard's condition (iii).
Lean checks this proof with `propext`, `Classical.choice` and `Quot.sound`
only.

## Proof

The Lean term is one application:

```
bernsteinBlockCharacterization_of_statements.{uF, uV}
  rationalCuspidalInertiaDecomposition.{uF, max uF uV}
  rationalWholeCuspidalCategoryDecomposition.{uF, max uF uV}
  Aubert.General.RepresentedParabolic.leviInductionNoSupercuspidalSubquotient.{uF, max uF uV}
  bernsteinBlockJacquetFaithful.{uF, uV}
  rationalSummandSmallProgenerator.{uF, max uF uV}
```

- `bernsteinBlockCharacterization_of_statements` (module
  `BernsteinBlockCharacterizationStatementInputs`,
  [Markdown](BernsteinBlockCharacterizationStatementInputs.md)) derives
  `BernsteinBlockCharacterizationStatement.{uF, uV}` from five propositions,
  taken at the universes displayed above.
- `rationalCuspidalInertiaDecomposition` (module
  `RationalCuspidalInertiaDecompositionProof`) proves
  `RationalCuspidalInertiaDecompositionStatement`, Renard VI.3.3.1: the inertia
  block of an irreducible cuspidal representation and its complement decompose
  the smooth category. [Markdown](RationalCuspidalInertiaDecompositionProof.md)
- `rationalWholeCuspidalCategoryDecomposition` (module
  `RationalWholeCuspidalDecompositionProof`) proves
  `RationalWholeCuspidalCategoryDecompositionStatement`, Renard VI.3.5: the
  smooth category is the product of its all-cuspidal-subquotient factor and the
  factor without a nonzero cuspidal subquotient.
  [Markdown](RationalWholeCuspidalDecompositionProof.md)
- `Langlands.Aubert.General.RepresentedParabolic.leviInductionNoSupercuspidalSubquotient`
  (module `Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof`)
  proves `LeviInductionNoSupercuspidalSubquotientStatement`, Renard VI.5.2 for
  represented parabolics: normalized induction from a proper parabolic has no
  irreducible supercuspidal subquotient.
  [Markdown](../Exponents/LeviInductionNoSupercuspidalSubquotientProof.md)
- `bernsteinBlockJacquetFaithful` (module `BernsteinBlockJacquetFaithfulProof`)
  proves `BernsteinBlockJacquetFaithfulStatement`, Renard VI.10.3: the
  norm-kernel summand induction of a cuspidal datum maps nonzero into the
  standard Jacquet module of every nonzero object of the datum's Bernstein
  block. [Markdown](BernsteinBlockJacquetFaithfulProof.md)
- `rationalSummandSmallProgenerator` (module
  `RationalSummandSmallProgeneratorProof`) proves
  `RationalSummandSmallProgeneratorStatement`, Renard VI.4.1: the compact
  induction of an irreducible subrepresentation of the restriction of an
  irreducible cuspidal representation to the common norm kernel is a small
  progenerator of its inertia block. [Markdown](RationalSummandSmallProgeneratorProof.md)

Each of the five proofs holds for all universes. The universe arguments are
those the reduction asks for: VI.3.3.1, VI.3.5, VI.5.2 and VI.4.1 at carrier
universe `max uF uV`, because the reduction applies them to representations of
standard Levi subgroups with carriers in `max uF uV`, and VI.10.3 at `uF, uV`,
like the target. So the term has exactly the type of the target statement.

### The route inside the reduction

The reduction composes published modules (details in their Markdown):

1. **Per-family inputs.** `bernsteinBlockCharacterizationLeviInputs_of_statements`
   gives, for each standard family, the Levi block projection
   `BernsteinLeviBlockProjection` and the geometric exclusion
   `BernsteinInducedInertiaJacquetExclusion`. The projection comes from
   VI.3.3.1 on the standard Levi of each datum
   (`bernsteinLeviBlockProjectionOfRationalInertiaDecomposition`, module
   `BernsteinLeviInertiaProjection`). The exclusion says that a datum not
   related to `a` is not a subquotient of `r_Q^G(i_P^G(τ))` for `τ` in the
   inertia block of `ρ`. VI.3.5 makes every object of that inertia block
   supercuspidal (`bernsteinInducedInertiaJacquetExclusion_of_supercuspidal`,
   module `BernsteinDecompositionInputsAssembly`), and the supercuspidal case
   follows from the geometric lemma VI.5.3 and VI.5.2
   (`bernsteinJacquetExclusionOfInertiaBlockSupercuspidal`, module
   `BernsteinInducedInertiaGeometricExclusion`).
2. **Block ⇒ (i).** `bernsteinFixedLeviBlockEmbedding_of_projection` (module
   `BernsteinFixedLeviEmbeddingReduction`) embeds a block object `V` in a
   single induction `i_P^G(τ)`, where the projection of step 1 maps
   `r_P^G(V)` to `τ` in the inertia block of `ρ` (from VI.3.3.1, onto the
   `D`-component): the map is the first-adjointness transpose of that
   projection, and VI.10.3,
   with VI.4.1 placing the summand progenerator in the Levi inertia block,
   shows that its kernel is zero.
3. **(i) ⇒ (ii) ⇒ (iii) ⇒ block.** `bernsteinBlockCharacterization_of_embedding_and_exclusion`
   (module `BernsteinSupportJacquetPresentation`) closes the cycle. (i) ⇒ (ii)
   keeps the same witnesses. (ii) ⇒ (iii) uses the geometric exclusion, the
   exactness of normalized Jacquet functors along standard parabolics and their
   commutation with direct sums. (iii) ⇒ block: for an irreducible subquotient
   `π` of `V` there is a cuspidal datum `b` whose induction contains `π` and
   whose representation is a quotient of the Jacquet module of `π`; exactness
   makes it a subquotient of `r_Q^G(V)`, so (iii) relates `b` to `a`, and the
   induction containing `π` places `π` in the block of `a`.

## Correspondence with Renard

Renard obtains (i) and (iii) from the proof of the Bernstein decomposition, via
`V ↪ ⊕_Q i_Q^G(r_Q^G(V)_sc)` grouped by inertial classes, and rewrites the
factor of a class conjugate to `(M, D)` as an induction from `P`. The
implemented route proves (i) directly along the fixed parabolic `P`, through
first adjointness and VI.10.3, and does not compare inductions from different
standard parabolics with conjugate Levis. Its witness for (i) is a single
induction `i_P^G(τ)`, which is a sum of one term. (ii) ⇒ (iii) follows
Renard: exactness of `r_Q^G` and the geometric lemma (VI.5.3).
