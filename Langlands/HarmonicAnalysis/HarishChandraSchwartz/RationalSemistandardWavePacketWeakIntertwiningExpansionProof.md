# The pointwise weak intertwining expansion

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningExpansionProof`,
namespace `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.

**Main theorem.** `commonLeviWeakTermIntertwiningExpansion :
CommonLeviWeakTermIntertwiningExpansionStatement C hindex Q hK hPK ρ hi`, for all
the data of the statement (module
`RationalSemistandardWavePacketWeakIntertwiningInputs`) and its independent
universes `u` (field) and `uV` (representation carrier). The statement pair is
imported unchanged, and the theorem is declared with the variable list of the
statement's module, so its type is exactly the statement.

## What is proved

Under the hypotheses of the statement, fix `τ ∈ F^×` with `τⁿ → 0`, a component
`t`, an index `q` with the same Levi, lifts `lift s` of the semistandard Weyl
classes `s`, a section `v` and a Levi point `m`. For almost every orbit point
`ω` and every point `u` of the radical of `q`, the weak term
`commonLeviWeakTerm C τ t q v m ω u` equals the finite sum over `s` of
`commonLeviWeakIntertwiningSummand C hi (lift s) v m ω u`, that is, of
`γ⁻¹ · oppositeIntegrand` of the compared opposite value of `v` at the Weyl
conjugate of the representative of `ω`. This is formula (6) of Waldspurger
VI.4.1(ii), obtained pointwise from the Jacquet branch decomposition of
Proposition V.1.1. The proof does not use a density or continuation argument for
the weighted coefficient: at almost every orbit point the inducing
representative is regular, and the branch decomposition is evaluated directly
at the unit parameter.

## Structure of the proof

1. **Coefficient tensors.** `sourceCoefficientTensor` writes the orbit
   coefficient of `v` at the representative `A` of `ω` as the coefficient of an
   ambient coefficient tensor `w` of the normalized induction `π` of `A`
   (`componentCoefficient_mem_coefficientFunctionSpace`).
2. **The branch expansion.** `branchCoefficient B p hp hB E w m` is the branch
   coefficient of `RationalDynamicWeakForwardExpansion`: the coefficient of `B` at
   `m` of the compact picture of `w`, paired by evaluation at the identity with
   the forward dual continuation `p` at the inverse trivial parameter.
   `regularRepresentative_weakCoefficient` applies
   `dynamicWeakCoefficientTensor_eq_sum_of_forwardContinuations` to the branches
   `weakJacquetBranch C (lift s) A` (module
   `RationalSemistandardWeakJacquetBranchData`). For a normalizer-regular
   representative they are irreducible, square integrable modulo the split
   centre, pairwise inequivalent, equivalent after induction to `π`, and their
   number is bounded by the weak Jacquet length bound
   (`weakExpansion_sourceLength`); the scalars by which the contracting element
   acts come from `exists_unitaryScalarRestriction_of_squareIntegrable`. The
   weak coefficient is then the sum over `s` of `γ⁻¹` times the branch
   coefficients.
3. **The continuations.** For a representative regular in the sense of
   `RegularRepresentative`, `regularBranchForward` is `branchForward` (module
   `RationalSemistandardWeakBranchCoefficient`) applied to a continuation regular
   at the trivial parameter (`weakBranchOriginal_existsRegular`), and
   `regularBranchForward_regular` gives regularity at the inverse trivial
   parameter (`branchForward_regular_one`).
4. **Reduction to one summand.** `BranchSummandComparison` says that for every
   such representative, every `w` with the orbit coefficient of `v`, every `m`
   and `x`, `γ⁻¹` times the branch coefficient of the right translate of `w` by
   `x` at the Levi point `weakLeviPoint C m` equals
   `weakIntertwiningSummandFiber C n A hi v m x`. `weakExpansion_of_branchComparison`
   derives the statement from it. The hypotheses give `K_t = K` and the compact
   factorizations along the parabolics of the opposite cocharacter `ξ` and of
   `ξ⁻¹` (`isIwasawaPair_dynamicParabolic_of_minimal`); the constants `γ` of the
   two parabolics agree (`sourceConstantParabolicIndependence`); almost every
   orbit point has a normalizer-regular representative
   (`ae_normalizerRegularRepresentative`) that is regular for every Weyl lift
   (`ae_regularRepresentative`); the weak term at `u` is the weak coefficient of
   the right translate of `w` by `u`
   (`oppositeWeakConstantTerm_eq_dynamicWeakCoefficientTensor_of_cocharacter_eq`);
   and the branch expansion of step 2 is compared summand by summand.
5. **One summand.** `actualOppositeFiber_coefficient` and
   `comparedOppositeValue_coefficient` show that the coefficient
   (`ActualConjugateLeviCoherence.coefficientMap`) of the compared opposite value
   of `v` is the orbit coefficient of `v`, through the target fibre equivalence
   of the Weyl comparison and `fiberCoefficient_fiberComparison`.
   `branchSummand_key` instantiates `weakBranchCoefficient_eq_oppositeIntegrand`
   with this fibre vector: the branch coefficient equals the opposite integrand
   of the compared opposite value at the same point of `G(F)`.
   `branchSummandComparison` multiplies by `γ⁻¹`; the result is
   `weakIntertwiningSummandFiber` by its definition. The last step uses `kexact`
   (module `Langlands.Tactic.KernelCongr`) to match the two statements, which
   were elaborated in modules with different local instance lists.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Proposition
V.1.1 (printed pp. 289–292) and VI.4.1(ii), formula (6) (printed pp. 309–310);
literature id `waldspurger-2003-plancherel`.
