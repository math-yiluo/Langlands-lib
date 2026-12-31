# Separation at one label from the inducing Levi estimates

`fixedSeparation` proves `FixedSeparationStatement`. It uses only the
slice, proper induction inputs and finite enumerations supplied by
`fullSeparation`. Fix a slice and a label \(s\). The singleton \(\{s\}\)
satisfies `DistinctLabels`. The twist preserves the canonical subgroup
because it comes from an algebraic automorphism.

For a restricted tensor test, `restrictedSlice` supplies the adelic test
condition needed by `properTrace`. From `CanonicalDiscreteTraceClass` on
each inducing Levi, `properTrace` gives trace norm estimates for the proper
terms and Fourier inversion at height zero. `selectedMain` supplies the main
estimate on the singleton. Thus `properSliceSeparation` applies without an
estimate for the entire ambient discrete spectrum. It identifies the shifted
label when the character is trivial and establishes trace integrability and
separation with the integrated proper sum.

The inversion in `properTrace` works for every realizing transfer and
standard intertwiner. In its finite sum, `properCoefficient` and
`leviWeylCount` replace each coefficient by the Levi orbit size times the
semistandard weight. This gives `orbitSum`, independently of the choice of
realizing operators. Taking the transfer and intertwiner of the proper terms
themselves yields the claimed splitting of the normalized discrete coefficient.
