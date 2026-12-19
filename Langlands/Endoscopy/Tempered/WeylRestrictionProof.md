# Restricting a normalized Weyl operator along a coset: proof

`Langlands.Endoscopy.Tempered.weylRestriction` proves
[`WeylRestrictionStatement`](WeylRestrictionStatement.md) in all four universe
parameters `g`, `h`, `v` and `t`, for the type exactly as stated there. It proves both
conclusions: the evaluation identity for the normalized operators and the identity
for their self-maps. The sources and the meaning of the hypotheses are on the
statement page. The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Notation

Write $N_P$ and $N_Q$ for the radicals `P.N` and `Q.N`, $w$ and $u$ for the
representatives `w.rep` and `u.rep`, and $f_z$, $a_z$ for the two families of sections.
Write $(R_zf_z)(x)$ for `P.eval (w.act (π z)) (R z (f z)) x` and $(T_za_z)(b)$ for
`Q.eval (u.act (σ z)) (T z (a z)) b`. The quotients are
$X_P=$ `WeylQuotient P.N P.N w.rep` with measure $\mu$ and
$X_Q=$ `WeylQuotient Q.N Q.N u.rep` with measure $\nu$, and $[n]$ is the class of $n$.

## Step 1: reduction to scalar tests

The representation $\sigma_0$ of `Q.M` on $X$ is smooth, and `Q.M` has a cofinal family
of compact open subgroups. By `smoothBidual_injective_of_compact_cofinal`, a vector of
$X$ is therefore determined by its values on the smooth dual vectors
$\ell\in$ `SmoothDual (σ 0)`. Fix such an $\ell$. By hypothesis $\ell'=\ell\circ p$ is a
smooth dual vector of $\pi_0$. Put

$$
\alpha(z)=\ell'\bigl((R_zf_z)(x)\bigr)=\ell\bigl(p((R_zf_z)(x))\bigr),\qquad
\beta(z)=\ell\bigl((T_za_z)(b)\bigr).
$$

It suffices to prove $\alpha(0)=\beta(0)$. Applied to the flat families $f$ and $a$, the
points $x$ and $b$ and the test vectors $\ell'$ and $\ell$, the fields
`WeylLine.regular` of the two lines say that $\alpha$ and $\beta$ are meromorphic on $S$
and continuous at $0$.

## Step 2: the two integrals agree near s

Take $z$ in a punctured neighbourhood of $s$ on which all of the following hold:
both integral formulas (`WeylLine.integral`), smoothness of $\ell'$ for the dual of
$\pi_z$ and of $\ell$ for the dual of $\sigma_z$ (`WeylLine.smooth`), the hypothesis
relating the two families of sections, and $r(z)\neq 0$. The definition of
`HasWeylIntegral` supplies functions $F$ on $X_P$ and $F'$ on $X_Q$ with

$$
F([n])=f_z(w^{-1}nx)\quad(n\in N_P),\qquad F'([y])=a_z(u^{-1}yb)\quad(y\in N_Q),
$$

whose weak integrals (`HarmonicAnalysis.SmoothWeakIntegral.HasIntegral`) are
$r(z)\,(R_zf_z)(x)$ and $r(z)\,(T_za_z)(b)$. Testing with $\ell'$ and $\ell$, which are
smooth at $z$, gives

$$
\int_{X_P}\ell'(F)\,d\mu=r(z)\,\alpha(z),\qquad \int_{X_Q}\ell(F')\,d\nu=r(z)\,\beta(z).
$$

Only these values are used, not the integrability that `HasIntegral` also records.

For $y\in N_Q$, the map $\iota$ is a homomorphism with $\iota(u)=w$ and
$\iota(y)=e(y)$, so $\iota(u^{-1}y)=w^{-1}e(y)$. The hypothesis on the sections at
$u^{-1}y$ therefore reads $p\bigl(f_z(w^{-1}e(y)x)\bigr)=a_z(u^{-1}yb)$. Since
$q([y])=[e(y)]$, this says $\ell(F'([y]))=\ell'(F(q[y]))$. Every point of $X_Q$ is a
class $[y]$, so $\ell\circ F'=\ell'\circ F\circ q$. The change of variables along the
measurable equivalence $q$ (`MeasureTheory.integral_map_equiv`) and the hypothesis
$q_*\nu=\mu$ give

$$
\int_{X_Q}\ell(F')\,d\nu=\int_{X_Q}\ell'(F\circ q)\,d\nu
=\int_{X_P}\ell'(F)\,d(q_*\nu)=\int_{X_P}\ell'(F)\,d\mu .
$$

Hence $r(z)\beta(z)=r(z)\alpha(z)$, and $\beta(z)=\alpha(z)$ because $r(z)\neq0$. This is
the germ identity `LocalCoefficientGerm 1 α β s`: $1\cdot\beta=\alpha$ on a punctured
neighbourhood of $s$.

## Step 3: continuation to zero

`LocalCoefficientGerm.continueOn` applies with coefficient the constant function $1$,
which is meromorphic on $S$ (`MeromorphicOn.const`), and with $\alpha$ and $\beta$,
which are meromorphic on $S$ by Step 1. Since $S$ is preconnected and contains $s$ and
$0$, it carries the identity $\beta=\alpha$ to a punctured neighbourhood of $0$. Both
functions are continuous at $0$, so along the filter $\mathcal N_{\neq}(0)$ of punctured
neighbourhoods they tend to $\beta(0)$ and $\alpha(0)$. This filter is nontrivial on
$\mathbb C$, and uniqueness of limits (`tendsto_nhds_unique_of_eventuallyEq`) gives
$\alpha(0)=\beta(0)$. By Step 1 this proves the first conclusion,

$$
p\bigl((R_0f_0)(x)\bigr)=(T_0a_0)(b).
$$

## Step 4: the self-maps

Let $A$ and $B$ be the given equivalences and $p'$ a linear map with $p'A=Bp$. By
`Lift.selfMap_eval` the two self-maps evaluate to $A\bigl((R_0f_0)(x)\bigr)$ and
$B\bigl((T_0a_0)(b)\bigr)$. Applying the commuting square to $(R_0f_0)(x)$ and then
the first conclusion,

$$
p'\Bigl(A\bigl((R_0f_0)(x)\bigr)\Bigr)=B\Bigl(p\bigl((R_0f_0)(x)\bigr)\Bigr)
=B\bigl((T_0a_0)(b)\bigr).
$$
