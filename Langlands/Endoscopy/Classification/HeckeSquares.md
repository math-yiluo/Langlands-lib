# Positivity from the full discrete Hecke trace

`HeckeSquaresStatement` gives a sufficient global input for the unitarity argument in `SquareComparison`. Its motivation is the restricted discrete comparison and selection in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). The use of adelic squares here is a derived criterion. It requires a property of the selecting tests beyond the auxiliary trace identities in those arguments.

For a `HeckeStage` over a number field, `adelicSquares` consists of finite sums in the test space of tests equal pointwise to
$$
 (b^* * b)(y)=\int \overline{b(s^{-1})}\,b(s^{-1}y)\,ds
$$
for integrable complex functions $b$ on the adelic group, using `Measure.haar`. The first conclusion says that every `HeckeDiscrete.IsTrace` is real and nonnegative on this additive submonoid. This is the trace of the compression to the whole discrete subspace selected by the class map, radius and class value.

At a distinguished key, a `Fibre.SquareModel` gives such a discrete trace over the number field of the fibre and a map taking a local identity test and an auxiliary test to a global test. For each component character it requires a selector on the endoscopic supports. For that same selector, all `identitySquare` tests formed with the allowed smooth unitary characters must map into `adelicSquares`. The second conclusion gives `PositiveSelection` for the composite `main` of the test map and the discrete trace. It requires no expansion of the spectral term in the endoscopic auxiliary characters.

For `LocalSystem.componentClaims`, `squareComparisons` sets the late predicate to `SquareInput`. At each key in `GlobalCase`, both `SquarePrior` and `SquareInput` require regularity and right invariance of the distinguished Haar measure. The former requires a model with `RestrictedProduct`, including the actual comparison for its test map, proper-term vanishing, auxiliary prescription and matching. The latter asks for `SquareExtracted`, meaning positivity of each Fourier distribution on the supported squares and an unsigned sum equal to the global orbit count times the local packet trace.

The last conclusions derive this late predicate from `AllParameters` and `SquarePrior`, then give `UnitaryStage` from the late predicate and unitarity off `GlobalCase`. Construction of the test map and selectors, the restricted comparison, and the local argument on the complementary range remain separate inputs.
