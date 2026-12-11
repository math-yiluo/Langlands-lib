# The finite length of the Jacquet module from its inputs: proof

The module `Langlands.Representation.RealReductive.JacquetModuleFiniteLengthReductionProof`
proves `jacquetModuleFiniteLengthReduction : JacquetModuleFiniteLengthReductionStatement.{u, v, w}`
(module `JacquetModuleFiniteLengthReductionStatement`). Given
`CasselmanNilradicalQuotientStatement` (for a nonzero finitely generated admissible module `X`,
the quotient `X / 𝔫_ℂ X` is finite-dimensional and `𝔫_ℂ X ≠ X`), the splitness
of the Cartan subalgebras of a finite-dimensional complex Lie algebra whose radical is its centre,
the Harish-Chandra isomorphism, the finiteness of the root reflection group and the separation of
the orbits of a finite group by invariant polynomials, it proves
`JacquetModuleFiniteLengthStatement`: for a linear real reductive group `R` of inner type, a
minimal parabolic pair `P` and a finitely generated admissible `(𝔤_ℂ, K)`-module `X`, the
Jacquet module `X^*[𝔫] = X.jacquetModule P` is stable under the transposed action of `𝔤_ℂ`, and
its `𝔤_ℂ`-stable subspaces satisfy the ascending and descending chain conditions.

The route is the proof of Wallach, *Real Reductive Groups I* (1988), Lemma 4.1.4 (printed
pp. 110–111), through Lemma 4.1.3 (printed pp. 109–110).

## Results

- `exists_rootReflection_eq_of_invariantEvaluation`: for a finite-dimensional complex Lie
  algebra `L` in universe `u`, a Lie subalgebra `H` whose root reflection group
  `rootReflectionGroup H` is finite, and weights `Λ, Λ' : H →ₗ[ℂ] ℂ` with the same values on
  every element of `reflectionInvariantSubalgebra H`, some element `s` of the root reflection
  group satisfies `s Λ = Λ'`. This is `InvariantEvaluationStatement` applied to the field `ℂ`,
  the space `H` and the group `rootReflectionGroup H` acting on `Module.Dual ℂ H = H →ₗ[ℂ] ℂ`
  through its inclusion `(rootReflectionGroup H).subtype`. Its invariance hypothesis is
  membership in `reflectionInvariantSubalgebra H`. Reflexivity of `H` holds because `H` is
  finite-dimensional.
- `jacquetModuleFiniteLengthReduction`: the proof of the reduction statement.

## Proof of `jacquetModuleFiniteLengthReduction`

Fix the hypotheses `hcas` (`CasselmanNilradicalQuotientStatement`), `hsplit` (split Cartan subalgebras), `hhc` (Harish-Chandra
isomorphism), `hW` (finite root reflection group) and `hinv` (invariant evaluation), and `R`,
`P`, `X` as in `JacquetModuleFiniteLengthStatement`.

1. Stability of `X^*[𝔫]` under `𝔤_ℂ` is `GKModule.isLieStableDual_jacquetModule` (module
   `JacquetModuleLieStable`), which needs no hypothesis.
2. `X / 𝔫_ℂ X` is finite-dimensional: if `X` is zero this is automatic; otherwise it is the
   first clause of `hcas`. In Wallach's book this clause is a consequence of Osborne's
   Corollary 3.7.2 (printed p. 96): `X` is finitely generated over `U(𝔫_ℂ)`, so its quotient by
   the augmentation ideal, `X / 𝔫_ℂ X`, is spanned by the images of finitely many generators.
   The second clause of `hcas`, `𝔫_ℂ X ≠ X`, is Casselman's Theorem 3.8.3 (printed p. 98); this
   proof does not use it.
3. `R.complexLieAlgebra` has central radical
   (`LieCentralRadical.hasCentralRadical_baseChange_restrictScalars` applied to
   `R.hasCentralRadical_lieAlgebra`).
4. The chain conditions follow from `GKModule.wellFounded_jacquetSubmodules_of_cartan` (module
   `JacquetModuleSplitCartan`). Its hypotheses are:
   - `X` is finitely generated;
   - every vector of `X` is `Z(𝔤_ℂ)`-finite, by the Library's
     `isEnvelopingCenterFinite_of_admissible` (module `AdmissibleCenterFinite`) applied to the
     compatibility `X.compatible` of `X`, its admissibility, and the fact that in inner type
     `Ad(k)` fixes the centre of the enveloping algebra for every `k ∈ K`
     (`innerTypeEnvelopingCenter`, module `InnerTypeEnvelopingCenterProof`);
   - every Cartan subalgebra of `R.complexLieAlgebra` is split, by `hsplit`;
   - for a split Cartan subalgebra `H`, a real-regular `Y ∈ H` and a character `χ` of the
     enveloping centre, only finitely many weights `λ` have `z - χ(z)` in the mirror Verma right
     ideal `vermaIdeal H Y λ` for all central `z`. This is `finite_vermaCentralFibre` (module
     `VermaCentralFibre`), applied to the isomorphism `hc` and its Verma compatibility given by
     `hhc` and to a weight basis `B` of `H` (`IsSplitCartan.nonempty_weightBasis`). Its two
     other inputs are the finiteness of `rootReflectionGroup H`, which is `hW` applied to `ℂ`,
     `R.complexLieAlgebra` and `H`, using that `H` is abelian and gives an adjoint weight
     decomposition (fields of `IsSplitCartan`), and the orbit property, which is
     `exists_rootReflection_eq_of_invariantEvaluation hinv H`.

## Helper modules

The reduction uses the following modules.

- `Langlands.Representation.RealReductive.JacquetModuleLieStable`: `𝔤_ℂ`-stability of `X^*[𝔫]`;
- `Langlands.Representation.RealReductive.JacquetModuleWeights`: generalized eigenspaces of the
  regular element `H₀` on `X^*[𝔫]`, given that `X / 𝔫 X` is finite-dimensional;
- `Langlands.Representation.RealReductive.JacquetModuleChainCondition`: chain conditions from a
  finite set of eigenvalues of `H₀` on subquotients;
- `Langlands.Representation.RealReductive.JacquetModuleHighestWeight`: highest weight vectors in
  subquotients of `X^*[𝔫]` (Wallach, Lemma 4.1.3), giving the chain conditions from a split
  Cartan subalgebra through `H₀` and finitely many Verma parameters per central character;
- `Langlands.Representation.RealReductive.JacquetModuleSplitCartan`: the choice of such a Cartan
  subalgebra and positive system;
- `Langlands.Algebra.HarishChandra.CartanThroughElement`, `RootKernelEigenvector`,
  `VermaCharacter` and `VermaCentralFibre`: a Cartan subalgebra through an element, highest
  weight eigenvectors, central characters of mirror Verma right ideals, and the finiteness of
  the Verma parameters with a given central character.

Each has its own Markdown page.
