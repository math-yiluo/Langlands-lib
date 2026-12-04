# Proof of spaced monomial cyclic transfer with the auxiliary twist condition

`Langlands.Global.henniartMonomialCyclicTransferExactStabilizerLocallyUnstableOfPremises.{uK, uW, uP}`
proves `HenniartMonomialCyclicTransferExactStabilizerLocallyUnstablePremisesStatement`
at the independent universes of the \(p\)-adic field, the relative Weil
representations and the cuspidal presentations.
[Statement and sources](HenniartMonomialCyclicTransferExactStabilizerLocallyUnstablePremisesStatement.md)

The proof takes the complex-place comparison from the Library theorem
`restrictedCyclicBaseChangeComplexPlaceCompatibility`. This comparison
gives both clauses of restricted B7 by
`restrictedCyclicWeakBaseChangeComplexPlaceReduction`, for the singleton
weak base change and for the orbit of the inducing class.
[Complex-place compatibility proof](../../Automorphic/Unramified/RestrictedCyclicBaseChangeComplexPlaceCompatibilityProof.md)
[Restricted B7 reduction](../../Automorphic/Unramified/RestrictedCyclicWeakBaseChangeComplexPlaceReductionProof.md)

The one-place reduction `Harris.proposition48AuxiliaryRestrictedCyclicReduction`
of Harris's Proposition 4.8 takes the resulting B7 along with the Galois
attachment with multiplicity, restricted regular induction, restricted stable
descent, restricted supercuspidal descent and the tower comparison. The proof
supplies the singleton branch by `Harris.proposition48RestrictedCyclicSingletonBranch`.
Other inputs come from the rank-one construction, parity normalization and
untwisting, parameter untwisting, the Mackey step and inheritance,
restricted distinctness and the prime branch, cuspidal spectral rigidity,
isobaric invariance, supercuspidality under cyclic weak induction and the
totally complex parameter bridge. Together these give
`Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement`.
[One-place reduction](HarrisProposition48RestrictedCyclicReductionProof.md)
[Singleton branch proof](HarrisProposition48RestrictedCyclicSingletonBranchProof.md)

The final application of `henniartMonomialCyclicTransferLocallyUnstableReduction`
uses the one-place spaced result and the split-or-unstable prime lift.
When the image of the cyclic field lies in the image of the inducing
field, this transfer uses the Mackey constituents. In the other case,
the local hypothesis at the auxiliary place excludes both a global
determinant self-twist and a non-split twist-stable pair. The prime lift
gives a unitary cuspidal singleton there, and restriction of weak
association gives the association over the cyclic field.
[Transfer reduction proof](HenniartMonomialCyclicTransferLocallyUnstableReductionProof.md)
[Transfer statement](HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.md)
