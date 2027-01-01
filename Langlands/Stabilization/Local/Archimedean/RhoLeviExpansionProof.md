# From the real-root correction to the single Levi sum

`rhoLeviExpansion` proves [`RhoLeviExpansionStatement`](RhoLeviExpansion.md).
The formulas are those of C. Mœglin and J.-L. Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, IX.5.4 (1)–(3), printed pp. 1068–1069
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The chamber identity and the analytic normalization precede the use of
[`LeviProductStatement`](../../../TraceFormula/Ordinary/WeightedCharacter/LeviProduct.md),
which is a hypothesis for both weighted conclusions.

## Which roots contribute

Write $e_a$ for the orthogonal projection of $e$ to $a$, and put
$d_e=2/\langle e,e\rangle$. For a real displacement $\Lambda\in a^*$
the argument in MW is imaginary, so the coroot displacement is
$s_e=i\Lambda(d_e e_a)$. Let $r_e(z)=\Gamma_0(z)^{(-1)^{N(e)}}$ and
$x_e=x(e)$. Regrouping the four products in (2) by the roots in (1),
[`rhoChambers_eq_prod`](RhoFamilyProof.md) gives one factor for each
$e\in T$. It is $1$ for $e\in S$ and otherwise equals $c_e(s_e)$, where

$$
c_e(s)=r_e(-x_e)\,r_e(x_e+s/2)^{-1}\,r_e(-x_e-s/2)^{-1}\,r_e(x_e+s).
$$

`rhoChambers_eq_scalarChambers` represents $S$ by a regular point $p$ of
$a$. Since $e_a\ne 0$, regularity gives $\langle e,p\rangle\ne0$.
The root set $R$ is closed under negation, so $-T\subseteq R$ and
$-e\in S$ exactly when $e\notin S$. Reindex the scalar product by
$\alpha=-e$. Linearity gives

$$
-i d_\alpha\Lambda(\alpha_a)=-i d_e\Lambda(-e_a)=s_e.
$$

Thus `rhoShift` uses the original $N(e),x_e$ and the correct argument.
The product over $\alpha\in(-T)\cap S$ equals `rhoChambers` for every
$\Lambda$. This step uses no cancellation of potentially zero factors.

## Analytic normalization

For $z$ outside the nonpositive integers,
[`gammaZero_ne_zero`](RationalNormalizationProof.md) gives a nonzero
quotient $\Gamma_0(z)=\Gamma_{\mathbb R}(z)/\Gamma_{\mathbb R}(z+1)$,
so both gamma values are nonzero. Mathlib's `differentiable_Gammaℝ_inv`
gives an analytic reciprocal everywhere. Inverting it at the two points
proves analyticity of the numerator and denominator near $z$. The
quotient and its integer power $r_e$ are therefore analytic and nonzero
at $z$.

Since $x_e\notin\mathbb Z$, this applies at $x_e$ and $-x_e$.
`analyticAt_rhoCorrection` composes the two reciprocals with the half
shifts and the last factor with the full shift. At $s=0$ the factors
cancel in pairs, giving $c_e(0)=1$ by `rhoCorrection_spec`.
`rhoShift_spec` restricts the complex analytic germ to real scalars and
composes with $t\mapsto-i d_\alpha t$, which sends zero to zero.

## Weighted limit and trace

For a smooth chamber germ $c$, `product_limit` applies the analytic
product clause of `LeviProductStatement` to $-T$ and `rhoShift`.
Every summand in `cM` uses a chamber $S\in\texttt{parabolics}(R,a)$,
so the chamber identity replaces `correct` by the product $\rho c$
throughout the sum. Consequently, as $\Lambda\to0$ with all denominators
nonzero,

$$
\sum_S \frac{\rho_S(\Lambda)c_S(\Lambda)}{\theta_S(\Lambda)}
\longrightarrow
\sum_{L\in\texttt{leviSpaces}(R,a)}\rho_M^L\,w_L^G(c^L).
$$

Here `rhoLeviCoefficient` is precisely the inner weight using the roots
of $R$ and indices of $-T$ vanishing on $L$. The induced family $c^L$
uses a refining chamber and extends the parameter from $L$ by orthogonal
projection.

Take $c$ to be `F.ratTraceFamily tr I l`, assumed to be a smooth chamber
germ. Finiteness makes `RhoNonvanishing` simultaneous near zero in all
chambers. There, [`IntertwiningFamily.traceFamily_eq`](RationalWeightedCharacterProof.md)
factors the ordinary trace into `F.rhoFamily` times $c$. The assumed
scalar agreement identifies this with $\rho c$.

Along `OutsideSplitting.approach R a`, the map $z\mapsto\langle z,\cdot\rangle$
tends to zero and avoids the restricted-root walls. By
`theta_ne_zero_of_offWalls` its image lies in the common domain of all
denominators. Composing the limit with this map and using the eventual
trace equality gives the limit defining `F.weightedCharacter`.
`Tendsto.limUnder_eq` identifies its value with the displayed Levi sum.
Each $w_L^G(c^L)$ is `F.inducedRationalWeightedCharacter` by definition.
The further interpretation in MW (3) as a trace for an induced
representation uses compatibility of intertwiners with induction, which
is outside this chamber calculation.
