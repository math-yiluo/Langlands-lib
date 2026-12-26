# From geometric stability to stable discrete projections

`adelicDiscreteStability` proves `AdelicDiscreteStabilityStatement`, the
inner quasi-split induction step of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. II, X.5.8, pp. 1216–1218. The proof
combines four theorems from the modules this file imports:
`adelicDiscreteDecomposition` (`AdelicDiscreteDecompositionStatement`),
`adelicTraceReduction` (`AdelicTraceReductionStatement`),
`adelicStableProjection` (`AdelicStableProjectionStatement`) and
`adelicUnitSum` (`AdelicUnitSumStatement`).

Throughout, $b$ is `B.stableCoefficients A d` $= d-\texttt{B.coefficients}$
and $SI$ is `B.stableDiscrete A (S.trace d)`, which by definition sends a
test $f$ to `S.trace d f - B.distribution f`.

## Two lemmas on the discrete model

`AdelicDiscreteModel.IsLift.atHeight_zero`. Let $g$ be a lift of $f$
(`M.IsLift K V f g`), with frequency profile $\varphi$ of integral one. By
`NormalizedDiscrete.coefficient_zero` (X.5.1, p. 1206), the height
coefficient `M.atHeight K V ν c g 0` is the integral over frequencies $p$
of `M.value K V ν c g p`. The lift condition rewrites the integrand as
$\varphi(p)\cdot$ `M.value K V ν c f 0`. The constant leaves the integral and
$\int\varphi=1$, so the coefficient equals `M.value K V ν c f 0`.

`AdelicDiscreteModel.Realizes.hasSum`. Assume `M.Realizes K S N d`,
`ram ⊆ V` and that $f$ has units outside $V$. The first component of
`Realizes` makes $d$ semi-finite. The last assertion of `adelicUnitSum` at
$V$ then gives
$\sum_\nu\sum_c$ `S.trace (S.part d V ν c) f` $=$ `S.trace d f`. The second
component of `Realizes` identifies each inner term with
`M.value K V ν c f 0`, and the sum is unchanged under this substitution.

## The proof

1. *Decomposition.* Apply the last assertion of
   `adelicDiscreteDecomposition` with `disc = S.trace d`, the exhaustion
   `B.Exhausts true` and the semi-finiteness of $d$ from `Realizes`. It gives
   three facts. First, $b$ is semi-finite and `S.trace b = SI`. Second,
   for every `V ⊇ ram`, the projections satisfy
   $b_\nu(c)=d_\nu(c)-\texttt{B.atPair V ν c}$. Third, on every test with
   units outside $V$, the sum over $c$ has finite support at each $\nu$
   with sum `S.traceAt b ν f`, the outer sum over $\nu$ converges
   absolutely, and the total is $SI(f)$.

2. *Stability of $SI$.* Let `V ⊇ ram` and $f \in$ `A.nullTests K V`.
   The decomposition of $f$ gives units outside $V$ by
   `AdelicTwist.Stability.Decomposed.isUnitOff`. Apply `adelicTraceReduction`
   to the expansion `X V hV f hf` with its `WeightedTransfer` hypothesis and
   the alternative `Inner`. It gives
   `difference = discreteDifference = S.trace d f - B.distribution f`,
   which is $SI(f)$. The hypothesis that the full difference vanishes
   therefore gives $SI(f)=0$, that is `A.StableAt K V SI`.

3. *Stable semi-finiteness of $b$.* Semi-finiteness comes from step 1, and
   stability of `S.trace b` at every `V ⊇ ram` follows from step 2 and
   `S.trace b = SI`.

4. *Conclusions at each `V ⊇ ram`.* Stability of $SI$ is step 2, and the
   projection formula is step 1. Under the detection, row-peak and
   spherical insertion hypotheses, the third assertion of
   `adelicStableProjection` for $b$, applied with step 3, gives stability of
   each projected trace `S.trace (S.part b V ν c)`. For a test $f$ with
   units outside $V$:
   - `Realizes.hasSum` gives the sum of the normalized traces at frequency
     zero;
   - for each lift $g$ of $f$, `IsLift.atHeight_zero` rewrites every term
     of the same sum, which gives the Fourier coefficient formula;
   - the finite support, absolute convergence and sum $SI(f)$ are the
     third fact of step 1.
