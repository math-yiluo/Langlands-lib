# Nonvanishing of normalized operators from the longest permutation

`TemperedHolomorphyOnClosedCone` is the holomorphy assertion in the Library's
`TemperedHolomorphyFor`. `normalizedValue_comp` specializes the cleared
meromorphic cocycle to values at regular parameters. It divides by the three
nonzero denominators in the identity of linear maps.

`NormalizedHolomorphicOnReorderings` gives the closed-cone holomorphy condition
for every permutation of a fixed family of blocks, with the Haar measure
parameter fixed. `normalizedValue_ne_zero_of_longest` uses this condition and
longest-permutation nonvanishing for the reorderings of an irreducible
admissible family. This restriction suffices because the sorted families in
the proof are reorderings of the original family.

`temperedHolomorphyFor_of_longest` assumes the cocycle, holomorphy on the closed
inversion cone, and nonvanishing of the longest operator at parameters with
weakly decreasing real parts. To deduce nonvanishing at an arbitrary allowed
permutation `σ` and parameter `s`, choose `τ` so that `t = τ⁻¹s` has weakly
decreasing real parts. Set `ν = w(στ)⁻¹`, where `w` is the longest permutation.
Both `τ` and `στ` are regular at `t` by the parameter order. If `(i,j)` is an
inversion of `ν`, then `(στ)⁻¹ i < (στ)⁻¹ j`. Thus `ν` is regular at `στt`.
The closed-cone assumption for `σ` gives regularity at `s`. If a value of `σ`
vanishes there, the cocycle first forces the value of `στ` at `t` to vanish and
then the value of `w` at `t` to vanish, contradicting the longest-element input.

This reduction formalizes the first part of the nonvanishing argument in
C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4)
22 (1989), §I.1 (2), printed pp. 608–609. Source ID
`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
