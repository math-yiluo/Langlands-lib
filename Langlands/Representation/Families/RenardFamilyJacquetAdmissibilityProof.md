# Renard VI.9.5: proof that the Jacquet module of an admissible `(G, B)`-module has finitely generated fixed modules

Module `Langlands.Representation.Families.RenardFamilyJacquetAdmissibilityProof`,
namespace `Langlands.Renard.AlgebraicFamily`.

The module contains one theorem,

`jacquetAdmissible : JacquetAdmissibleStatement.{u', uB', uV'}`,

for arbitrary independent universe levels `u'` (field), `uB'` (coefficient ring)
and `uV'` (carrier). Its type is exactly the Library proposition
`JacquetAdmissibleStatement` of module
`Langlands.Representation.Families.RenardFamilyJacquetAdmissibilityStatement`,
which formulates the finite-generation part of Renard 2026, VI.9.5 (printed
p.201 / PDF p.207). The statement and its comparison with the source are
explained in
[RenardFamilyJacquetAdmissibilityStatement.md](RenardFamilyJacquetAdmissibilityStatement.md).

## What is proved

Let `k` be a nonarchimedean local field, `G` a connected reductive group scheme
over `k`, with `G(k)` carrying its canonical topology and the stated locally
compact and nonarchimedean group instances. Let `p : P ⟶ G` be an actual rational
parabolic with rational Levi `l : M ⟶ P`, matching geometric unipotent radical
`r : U ⟶ P` and `hmul : IsIso (subgroupMultiplication l r)`, with `M(k)` carrying
`leviPointTopology l hl`. Let `B` be a commutative `ℂ`-algebra that is
Noetherian, of finite type over `ℂ` and reduced, and let
`ρ : Representation B (rationalPoints G) V` be smooth, with `V` flat over `B`
and `fixedVectors ρ K.toSubgroup` finitely generated over `B` for every compact
open subgroup `K` of `G(k)`. Then for every compact open subgroup `K'` of `M(k)`,
`fixedVectors (leviJacquetRepresentation p l r hp hr hl hmul ρ) K'.toSubgroup`
is a finitely generated `B`-module.

No admissibility over `ℂ`, finite length, finite-dimensionality of fixed
vectors, splitting or stabilization hypothesis is assumed: the theorem is the
unconditional proposition.

As recorded in the statement's Markdown, the proposition is the
finite-generation component of Renard's claim that `r_P^G` preserves
`B`-admissibility. Flatness of the Jacquet module (VI.8.3) is the separate
proposition `JacquetFlatStatement`; smoothness of the transported family and a
bundled functor `M(G, B) → M(M, B)` are not part of this theorem.

## The implemented proof

The proof is one application:

```lean
jacquetAdmissible_of_uniformCompressionStabilization
  RationalPointFamily.uniformCompressionStabilization.{u', uV'}
```

- `jacquetAdmissible_of_uniformCompressionStabilization` (module
  `Langlands.Representation.Families.RenardFamilyJacquetAdmissibilityReduction`)
  proves `UniformCompressionStabilizationStatement.{u', uV'} →
  JacquetAdmissibleStatement.{u', uB', uV'}`.
- `Langlands.Aubert.General.RationalPointFamily.uniformCompressionStabilization`
  (module `Langlands.Representation.Exponents.UniformCompressionStabilization`)
  proves `UniformCompressionStabilizationStatement.{u, v}`, the uniform
  stabilization Proposition of Renard VI.9.1, at arbitrary independent universes;
  it is used at `u := u'` and `v := uV'`.

Inspecting `jacquetAdmissible` reports only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## The route through the Library results

The theorem itself is the composition above; the mathematics is carried by the
two Library results it invokes, explained in their own Markdown files
([RenardFamilyJacquetAdmissibilityReduction.md](RenardFamilyJacquetAdmissibilityReduction.md),
[UniformCompressionStabilization.md](../Exponents/UniformCompressionStabilization.md)).
In summary:

1. **Uniform stabilization (VI.9.1 Proposition).** For the dynamic parabolic of
   a cocharacter `χ`, a compact open `K` and an element `g` central in the
   dynamic Levi with the Iwahori contraction properties, one exponent `b` makes
   the ranges of the powers of the compressed action on `V^K` stationary from
   `b` on, for every smooth complex representation. This is
   `uniformCompressionStabilization`.
2. **Generalized Jacquet lemma (VI.9.1 Theorem).**
   `RationalPointFamily.generalizedJacquetLemma_of_uniformCompressionStabilization`
   (module `Langlands.Representation.Exponents.GeneralizedJacquetReduction`)
   turns the stationary ranges into surjectivity of the fixed-vector Jacquet map
   `V^K → (V_N)^{K ∩ M}` for every smooth complex representation, with no
   admissibility hypothesis.
3. **Finite generation (VI.9.5, the argument of the VI.6.1 Corollary).**
   `jacquetAdmissible_of_generalizedJacquetLemma` realizes the actual parabolic,
   Levi and radical as dynamic ones by the Library proofs
   `Langlands.GroupScheme.parabolicDynamic` and
   `Langlands.GroupScheme.dynamicGeometricUnipotentRadical`, and chooses, for the
   given compact open `K'` of `M(k)`, a compact open `K` of `G(k)` with the
   Iwahori contraction properties and `K ∩ M` inside the transport of `K'` and
   inside the kernel of the normalizing character. It applies the generalized
   Jacquet lemma to the underlying complex representation of `V` (restriction of
   scalars along `ℂ → B`); since every `ρ(u)` is `B`-linear, the complex and the
   `B`-coinvariants coincide, so the surjection is a `B`-linear surjection onto
   the `K ∩ M`-fixed vectors of the family Jacquet module. Hence the
   `K'`-fixed module lies in the image of the finitely generated `B`-module
   `V^K`, and it is finitely generated because `B` is Noetherian.

Of the hypotheses on `B` and `V`, the route uses only that `B` is Noetherian;
flatness of `V`, reducedness and finite type of `B` are kept because they belong
to the statement, as the reduction's Markdown records.

## Provenance

This theorem composes published Library theorems and adds no new mathematical
claim. The source is David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.9.5
(printed p.201 / PDF p.207), which refers to the argument of the VI.6.1 Corollary
(printed pp.176–177 / PDF pp.182–183), with the generalized Jacquet lemma of
VI.9.1 (printed pp.195–197 / PDF pp.201–203) in place of the finite-dimensional
Jacquet lemma.
