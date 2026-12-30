# The sign of the outside factor in the restricted comparison

`LateOutsideComparisonStatement` refines `LateOrdinaryComparisonStatement` in two places. It uses orbital transfer to obtain the local products and ordinary spectral positivity to determine a sign. It is a conditional form of the comparison on product tests in Arthur, *The Endoscopic Classification of Representations*, Lemma 7.3.2 and (7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). The nonvanishing criterion comes from the square comparison in `OutsideSquares`.

## Data for a key of positive degree

`OrbitalTests` fixes the assembly of the simple lifts, the Hecke setup, the pair factors with signs and odd-pair condition, and the transfers. It assumes the auxiliary rows, the trivial split even endpoint convention, point ECR1 and ECR2 at all variable places, and the component choices of `LateComponentTrace`. The outside coordinate is trivial on the embedded variable groups. The setup includes the fixed field, local identifications, cuspidal embedding, comparison and spectral data, including sources for the proper Levi terms.

At each variable place `OrbitalMatches` asks for ordered orbital realization, grid generation and smooth matching on identity-supported tests as in `LateOrbitalTransfer`. Only the allowed representatives are used for even orthogonal groups. The factor \(O\) from the other places is fixed for the entire comparison. If the distinguished packet has an occurrence, the hypothesis on its value at the shifted origin is \(O(0)\ne 0\).

For each common class expansion and each joint test, `tests` requires `StableTest` for any local transfer product \(T\) of scale one, with individual terms
\[
  O(s_\psi+z)T(z).
\]
This includes a matching level for the joint test, vanishing on inactive data, isolated simple evaluation or supplementary comparison at the original datum, and lower product dictionaries and series at the other data. The statement gives existence and uniqueness of the function \(T\) before weighting. It makes no uniqueness assertion about matching functions or presentations by pure tensors.

## Conclusions and scope

The value \(O(0)\) is positive real if the packet is nonempty. One obtains `OrdinaryTests` at the same assembly, setup, distinguished transfer and signs. `LocalSystem.OrbitalPrior` asks for these orbital and individual stable inputs at every `GlobalCase` of a fixed index. It implies `L.row.EarlierInput`, with `Discrete` and `Earlier` on one fibre for each such parameter. No unitarity of the distinguished packet or formula for the Fourier coefficients is assumed. Constructing the arithmetic, orbital, spectral and individual stable inputs, including the indicated nonvanishing, is separate from this implication.
