# Renard VI.8.4 Proposition: proof

Lean module `Langlands.Representation.Families.InducedIrreducibilityOpenProof`,
namespace `Langlands.Renard.AlgebraicFamily`.

`inducedIrreducibilityOpen : InducedIrreducibilityOpenStatement.{u, v}` proves the
unchanged published proposition
`Langlands.Renard.AlgebraicFamily.InducedIrreducibilityOpenStatement` of
[RenardGenericIrreducibilityStatements](RenardGenericIrreducibilityStatements.md), at its
two arbitrary independent universes `u` (the field) and `v` (the carrier of the Levi
representation; the induced representations have carriers in `Type (max u v)`). The
theorem has no hypotheses, and its type is exactly the proposition.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026, VI.8.4 "Utilisation de la platitude", Proposition (printed p.192 / PDF
p.198) and its proof (printed pp.192–193 / PDF pp.198–199). Literature ID
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## What is proved

For every nonarchimedean local field `k : Type u`, every connected reductive `G` over
`Spec k` whose rational points, in the canonical topology, are locally compact and a
nonarchimedean group, and every actual rational parabolic `p : P ⟶ G` with rational Levi
`l : M ⟶ P`, geometric unipotent radical `r : U ⟶ P` and
`IsIso (subgroupMultiplication l r)` (the case `P = G` included), the following holds. Let
`ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M)` be irreducible and let `ψ₀` be an
unramified character of `M(k)`, an element of
`Plancherel.unramifiedCharacters (fun χ : rationalCharacters M =>
(Plancherel.rationalNormCharacters M χ).toMul)`, such that the normalized induction
`(leviInductionFunctor p l r hp hr hl hmul).obj (ρ ⊗ ψ₀)` is irreducible. Then there is a
polynomial `f : MvPolynomial (Fin (Plancherel.rationalImageRank M)) ℂ` in the canonical
coordinates of `X(M)` such that `ψ₀` lies in the principal open set
`Plancherel.rationalUnramifiedPrincipalOpen M _ f` and the induction of `ρ ⊗ ψ` is
irreducible for every `ψ` in that set.

No admissibility, finite-length, characteristic, splitness or countability hypothesis is
made on `G`, `ρ` or the induced representations. The facts the source proof uses (Jacquet's
admissibility theorem, compactness of `P(k) \ G(k)`, one compact open subgroup detecting all
irreducible subquotients of the induced twists, Burnside's theorem) are supplied by the
imported theorems below and their proofs; none is a hypothesis of
`inducedIrreducibilityOpen`.

## Proof

The assembly theorem
`InducedIrreducibilityOpenAssembly.inducedIrreducibilityOpen_of_statements`
derives `InducedIrreducibilityOpenStatement.{u, v}` from admissibility, compactness
and uniform detection. Published theorems supply the first two propositions. The
proof obtains uniform detection by applying the published reduction to three
published theorems. [InducedIrreducibilityOpenAssembly](InducedIrreducibilityOpenAssembly.md)

1. `Aubert.General.RationalPointsIrreducibleAdmissibleStatement.{u, v}` (Renard VI.2.2:
   every irreducible smooth complex representation of the rational points of a connected
   reductive group is admissible), by
   `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, v}`
   ([UniformAdmissibilityProof](../CuspidalSupport/UniformAdmissibilityProof.md)).
2. `RepresentedParabolic.ArbitraryParabolicQuotientCompactStatement.{u}` (Renard V.5.1
   Corollary: `P(k) \ G(k)` is compact for every represented parabolic), by
   `Langlands.Aubert.General.RepresentedParabolic.arbitraryParabolicQuotientCompact.{u}`
   ([ArbitraryParabolicQuotientCompactProof](../Exponents/ArbitraryParabolicQuotientCompactProof.md)).
3. `InducedTwistsUniformDetectionStatement.{u, v}` (one compact open subgroup of `G(k)` has
   nonzero fixed vectors in every irreducible subquotient of every induced unramified twist
   `i_P^G(ρ ⊗ ψ)`; the first paragraph of printed p.193 / PDF p.199 of the source proof).
   It is obtained from the reduction
   `Langlands.Renard.AlgebraicFamily.inducedTwistsUniformDetection_of_inputs`
   ([InducedTwistsDetectionReduction](InducedTwistsDetectionReduction.md)) applied to the
   published proofs of its three premises:
   - `Jacquet.StandardFixedVectorSubquotientGenerationStatement.{u, max u v}` (Renard VI.9.4
     Corollary), by `Langlands.Jacquet.standardFixedVectorSubquotientGeneration.{u, max u v}`
     ([StandardFixedVectorSubquotientGenerationProof](../Jacquet/StandardFixedVectorSubquotientGenerationProof.md));
   - `RepresentedParabolic.LeviSecondAdjointnessStatement.{u, v}` (Renard VI.9.6.1, second
     adjointness `i_P ⊣ r_{P̄}`), by
     `Langlands.Aubert.General.RepresentedParabolic.leviSecondAdjointness.{u, v}`
     ([LeviSecondAdjointnessProof](../Exponents/LeviSecondAdjointnessProof.md));
   - `BruhatTits.SpecialCompact.JointSpecialCompactBasisExistenceStatement.{u}` (Renard
     V.5.1–V.5.2, a special compact subgroup with its Iwasawa products and a simultaneous
     standard-parabolic neighbourhood basis), by
     `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{u}`
     ([JointBasisProof](../../BruhatTits/SpecialCompact/JointBasisProof.md)).

The Lean term instantiates the five input theorems at the universes listed above. The
module imports the two modules containing the implications and the five modules
supplying their closed inputs. The proof uses the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Route of the imported proofs

The assembly `inducedIrreducibilityOpen_of_statements` follows the source proof. It uses
the universal family over the regular functions on `X(M)`,
`ActualLevi.universalFamily`, whose fiber at `ψ` is `i_P^G(ρ ⊗ ψ)`; admissibility of `ρ`
and compactness of `P(k) \ G(k)` make every compact-open fixed space of the family finite
and free over the coefficients. Given the detecting subgroup `K`,
`InducedIrreducibilityOpenReduction.exists_principal_neighborhood_of_detection`
([InducedIrreducibilityOpenReduction](InducedIrreducibilityOpenReduction.md)) expresses
irreducibility of a fiber through the matrices of the compact averages on a basis of its
`K`-fixed vectors. By the finite matrix form of Burnside's theorem, these matrices generate
the full matrix algebra at `ψ₀`; a determinant of words in them
([MatrixGenerationWitness](MatrixGenerationWitness.md)) witnesses this, and is converted
into a polynomial in the canonical coordinates whose principal open set contains `ψ₀` and
on which the generation, hence irreducibility, persists.

For the detecting subgroup, the source argues through the cuspidal support of the
subquotients (the proof of VI.7.2 and Jacquet's lemma VI.6.1). The reduction
`inducedTwistsUniformDetection_of_inputs` takes another route: second adjointness and an
Iwahori contraction relative to the opposite parabolic show that each `i_P^G(ρ ⊗ ψ)` is
generated by its fixed vectors under a compact open subgroup chosen independently of `ψ`,
and the VI.9.4 Corollary, applied to a member `K` of the V.5.2 basis inside it, makes every
subquotient generated by its `K`-fixed vectors, so every irreducible subquotient has a
nonzero `K`-fixed vector. The Markdown of that module describes the argument in detail.
