# Distributional descent at the quarter turn and shear

The invariant rational sum in Arthur, *A stable trace formula II. Global
descent formulas*, §1, (1.4), pp. 11–13, has a distributional version in
this example. The calculation uses the lift ratios of *A stable trace
formula I. General expansions*, §1, (1.4), pp. 18–19, and the raw
coefficient and projection formulas in §2, (2.4)–(2.6), pp. 27–30.

Work over $\mathbb Q$ with trivial central data and a finite set $S$
containing the real and dyadic places. The constructions use
`CentralizerStatement`, `Hilbert90Statement`, `RestrictedProductStatement`
and `JordanStatement`. Write $\gamma$ for the ambient orbital index of
the quarter turn paired with the shear, $\alpha$ for the model shear
index, and $\ell$ for its unipotent label. Let $D,E$ be the respective
distribution bases and $C,A$ the coefficient families. In the formulas
below write $C_\gamma$ and $A_\alpha$ for their `aEll` entries.

Given a linear form $g_i$ on ambient tests for every rational fibre index
$i$, `quarterTurnSumForm` evaluates the [rational sum](ModelSum.md) on
$i\mapsto g_i(\varphi)$. Its linearity follows by `quarterTurnSum_eq`,
which evaluates this sum at the distinguished rational class $d_0$ of
the quarter turn. This uses the support of the outside-level indicator
and the component order calculation.

## Hypotheses and measure factors

Assume ordinary `GermTransport` $R$ for the model slice, the measured
input [RawQuarterTurn](RawQuarterTurn.md) for raw functions $F,B$, the
projection of $F$ to $C$ at $\gamma$ with `splitLevels`, and a
`UnipotentSeries.RawSource` for $A$ with raw function $B$ at
`modelLevels`. In particular the matching of singular orbital integrals
across groups on tests with equal normalized regular germs is a local
hypothesis.

`RawQuarterTurn.scale` uses the quotient measures $m,n$ and their
lift-to-basis ratios $b,d$ at the ambient pair $p$ and the pure
unipotent representative $y$ of the raw comparison. The latter meets
the model levels and belongs to the same local unipotent factor class
as the shear. The unipotent class theorem therefore identifies its
orbital index with $\alpha$. The raw source gives projection at that
admissible elliptic unipotent index. Isolation of both representatives
evaluates the projected coefficients as
$$
C_\gamma=F(p,m)b,\qquad A_\alpha=B(y,n)d.
$$
The indicator and pair stabilizer order are one. The raw relation gives
$F(p,m)=B(y,n)/z$, where $z$ is the unit relating the singular orbital
integrals. The measure comparison gives
$bD_\gamma=zd\,R^{\mathrm{ord}}_\ell$ as forms on ambient tests.
Consequently the single unit $u=b^{-1}zd$ satisfies
$$
D_\gamma=u\,R^{\mathrm{ord}}_\ell,\qquad C_\gamma u=A_\alpha.
$$
This argument allows either coefficient to vanish.

## Consequences

`RawQuarterTurn.distribution` identifies $C_\gamma D_\gamma$ with
`quarterTurnSumForm` after setting $g_{d_0}=A_\alpha R^{\mathrm{ord}}_\ell$.
The other inner forms are arbitrary.

`model_subsingleton_components` uses the explicit connected centralizer to prove
that the local rational component group is trivial. For a pair
$(\varphi,\psi)$ satisfying `JordanSlice.Matches`, the mean of pullbacks
in that condition thus has a single term. By
[inner invariance and agreement](../NeutralGermLabels.md),
$R^{\mathrm{ord}}_\ell(\varphi)=E_\alpha(\psi)$.
`RawQuarterTurn.tested` gives the scalar version of the rational sum
with value $A_\alpha E_\alpha(\psi)$ at $d_0$ and arbitrary complex
values elsewhere. Neither equality requires `BasisOn` or a separate
`ConjugationCompatible` hypothesis.

With `BasisOn` for the ordinary ambient block, the measure comparison
`matchesMeasure_neutral_iff` also identifies the label and forces
$b=zd$. Hence $u=1$. `RawQuarterTurn.normalized` gives the inverse
image $\ell$ of the ambient label under `neutralLabels`, the equality
$D_\gamma=R^{\mathrm{ord}}_\ell$ and the equality $C_\gamma=A_\alpha$.
