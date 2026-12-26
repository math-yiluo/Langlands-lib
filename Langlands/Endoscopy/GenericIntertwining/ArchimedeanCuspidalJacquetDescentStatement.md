# Descent of Jacquet continuation from minimal principal series

`CuspidalJacquetDescent` states a conditional reduction of `CuspidalJacquetContinuation`. It uses five propositions at common universes for the ambient algebra, the group and the representation space.

1. `MinimalJacquetContinuation` gives entire Jacquet families on minimal principal series for every inducing linear form.
2. `MinimalWhittakerBruhat` represents and determines continuous Whittaker functionals that kill sections vanishing on the selected slice. The tests are sections whose restriction to that slice has compact support.
3. `OpenCellJacquetSections` realizes the same normalized scalar test function times a smooth inducing vector at every exponent.
4. `CuspidalQuotientStages` gives an equivariant quotient from minimal induction, independent of the exponent in the compact picture. It also supplies its decomposition into a finite sum of continuous $U$-intertwiners with a comparison of slice values for each summand.
5. `JacquetIntegralWhittaker` gives equivariance of the absolutely convergent Jacquet functional.

The conclusion asks for weakly entire continuation on smooth induction with cuspidal discrete series data, assuming absolute convergence on a translated positive cone. The implication leaves the five input propositions as hypotheses.

## Origin of the reduction

Wallach, *Real Reductive Groups II*, §§15.6.6–15.6.7, pp. 398–400, uses induction in stages and a quotient independent of the exponent in the compact picture. This formulation compares the pulled back functionals on the full group using the minimal case of Theorem 15.4.1 and the open-cell characterization of Theorem 15.6.1. For a disconnected group one first compares each summand of the quotient on its own slice. The normalized sections identify a fixed inducing form for that summand throughout the original cone. The compact support test permits continuation of the comparison beyond the initial minimal chamber. The finite sum then kills the kernels of the quotient throughout the cone. The identity theorem along complex lines extends this vanishing to all exponents, so the sum descends.
