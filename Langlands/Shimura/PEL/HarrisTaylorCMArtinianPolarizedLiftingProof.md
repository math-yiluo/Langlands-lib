# Artinian lifting of the division-case Harris polarized rational action

`divisionCMPolarizedActionArtinianLifting` proves
`DivisionCMPolarizedActionArtinianLiftingStatement` for all of its parameters. The
CM hypothesis on \(F\) is not used. The statement is the following. Let
\(\varphi\colon R'\to R\) be a surjection of local Artinian rings whose kernel is
killed by the maximal ideal of \(R'\). Take a normalized positive polarized
rational action of the division algebra over \(\operatorname{Spec}R\), with an
arbitrary morphism of the thicker base to the spectrum of \(F\). Then there are
a thicker positive polarized abelian scheme with faithful rational action and
compatible involution, and an equivariant rational isometry between its
reduction and the given representative. The isometry has multiplier one in the
rational dual-pullback equation for every constrained dual evaluation.

## Structure of the proof

The theorem applies `divisionCMPolarizedActionArtinianLifting_of_poincareTensor`
to `artinianPoincareTensor`.

1. **Reduction to the filtered comparison.**
   `divisionCMPolarizedActionArtinianLifting_of_cohomology` derives the statement
   from two inputs: lifting of the underlying abelian scheme
   (`abelianArtinianLifting`) and the filtered de Rham comparison
   `ArtinianPolarizationCohomologyStatement`.
   - The morphism to \(\operatorname{Spec}F\) makes \(R'\) a
     \(\mathbb Q\)-algebra.
   - The polarization and integral multiples of a rational basis of the action
     lift simultaneously by the marked lifting criterion for a self-annihilating
     Hodge step.
   - The polarized assembly recovers positivity, the action, the involution and
     the multiplier-one equations.

   This follows the Hodge-theoretic lifting argument of Lan, *Arithmetic
   compactifications of PEL-type Shimura varieties*, 14 March 2021 revision:
   corrected pullback and the marked Hodge lifting criterion (Propositions
   2.1.6.4, 2.1.6.8 and 2.1.6.9, printed pp. 133–136) and the simultaneous
   lifting criterion for the polarization and endomorphisms (Corollary 2.2.4.8,
   printed p. 157). Lan's Proposition 2.2.4.9 (printed p. 158) chooses the
   isotropic invariant submodule using the integral structure and residue-field
   conventions of his §2.2.1. The Lean proof instead obtains an invariant
   self-annihilating summand for the rational action directly over the
   Artinian rational algebra (`ArtinianInvariantHodgeSummand`).
2. **The filtered comparison from the Poincaré tensor.**
   `artinianPolarizationCohomology_of_poincareTensor` derives the comparison
   from `ArtinianPoincareTensorStatement`. Transport the tensor by the corrected
   pullback of the reduced polarization. This gives a perfect skew pairing on
   degree-one de Rham cohomology and its specialization to the quotient. The
   specialization makes the reduced Hodge step self-annihilating. The Rosati
   adjunction and the marking compatibility come from the dual-endomorphism and
   marking identities of the tensor (Lan, printed pp. 156–157).
3. **Existence of the filtered Poincaré tensor.** `artinianPoincareTensor`
   (module `PoincareTensorQuotient`) uses the actual duals and, for each abelian
   scheme and finite cover, the unique tensor of degree-one de Rham classes
   whose cross cup product refines to the first Chern class of the Poincaré
   bundle (`poincareTensorOf`, `exists_poincareTensor`, `poincareTensor_unique`).
   The tensor has seven properties:
   - Marking and dual-endomorphism compatibility and skewness under a reduced
     polarization come from comparing two pullbacks of the Poincaré bundle along
     reduced morphisms (`CrossCupReducedComparison`, `CrossCupReducedSwap`).
   - Its function–function block vanishes, because the first Chern cocycle has
     no function component (`CrossCupFunctionBlock`).
   - Its function–form block is perfect: the tangent identification of the
     dual's tangent space with degree-one function cohomology, through dual-number
     points of the dual, plus Nakayama's lemma (`PoincareFunctionFormBlock`).
   - Hodge symmetry of ranks for abelian schemes over Artinian local
     \(\mathbb Q\)-algebras (`ArtinianHodgeSymmetry`) supplies the rank equality
     needed there.
   - Perfectness follows from skewness under the polarization and that block, by
     an injectivity argument modulo the maximal ideal (`SkewTensorPerfect`,
     `PoincareTensorPerfect`).
   - Hodge compatibility follows from perfectness and the block.
   - The quotient properties follow by extension of scalars to the square-zero
     quotient (`PerfectTensorQuotient`, `PoincareTensorQuotient`).

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
