# The twisted trace of a test function on a coset of an open subgroup

`Langlands.Endoscopy.Tempered.cosetRestriction` proves
[`CosetRestrictionStatement`](CosetRestrictionStatement.md) in its universe
parameters `g` and `v`, for the type exactly as stated there.

## Setting and notation

Let $H$ be an open subgroup of a locally compact Hausdorff totally disconnected
group $G$, let $\mu$ be a Haar measure on $G$ and let $\nu=\mu|_H$ be its
restriction, that is `μ.comap ((↑) : H → G)`. Let $\pi$ be a complex
representation of $G$ on $V$, admissible on $G$ and on restriction to $H$. For a
test function $\varphi$ on $G$ write $\pi(\varphi)$ for its integrated action
`Hecke.integratedAction μ π`, and for a test function $f$ on $H$ write
$\pi_H(f)$ for the integrated action of $f$ on the restricted representation
`π.comp H.subtype` with respect to $\nu$. By `BaseChange.twistedDistribution_apply`
the twisted distribution with operator $A$ at $\varphi$ is the finite-rank trace of
$\pi(\varphi)\circ A$. Let $f^\circ$ be the extension of $f$ by zero,
`SchwartzBruhat.extendZero hH f`, so that `cosetTest H hH r f` is the left
translate $L_r f^\circ$, $(L_r\varphi)(x)=\varphi(r^{-1}x)$.

The proof substitutes the hypothesis $\nu=\mu|_H$ and then proceeds in three
steps.

## Step 1: the zero extension acts as the restricted action

For every $x\in V$, $\pi(f^\circ)x=\pi_H(f)x$. Algebraic linear functionals
separate the points of $V$ (`Module.forall_dual_apply_eq_zero_iff`), so it
suffices to compare $L(\pi(f^\circ)x)$ and $L(\pi_H(f)x)$ for every linear
functional $L$. By `Hecke.integratedAction_dual` these are the scalar integrals
$$
\int_G F\,d\mu,\qquad F(y)=f^\circ(y)\,L(\pi(y)x),
\qquad\text{and}\qquad
\int_H f(h)\,L(\pi(h)x)\,d\nu(h).
$$
The function $F$ vanishes off $H$
(`SchwartzBruhat.extendZero_apply_of_not_mem`), so it equals its indicator on
$H$. By `BaseChange.integral_comap_subtypeVal` the integral over $G$ of this
indicator is the integral over $H$ of $F|_H$ for $\mu|_H=\nu$. Finally
$F(h)=f(h)\,L(\pi(h)x)$ for $h\in H$ (`SchwartzBruhat.extendZero_apply_of_mem`).

## Step 2: translation to the coset

`Hecke.integratedAction_leftTranslate` applies because a Haar measure is
left-invariant. It gives $\pi(L_r\varphi)=\pi(r)\circ\pi(\varphi)$. With Step 1,
$$
\pi(\texttt{cosetTest}\ H\ hH\ r\ f)=\pi(r)\circ\pi_H(f).
$$

## Step 3: cyclicity of the finite-rank trace

The left side of the statement is therefore the trace of
$\pi(r)\circ(\pi_H(f)\circ A)$. The operator $S=\pi_H(f)\circ A$ has
finite-dimensional range, because $\pi_H(f)$ does by
`Character.finiteRankIntegratedAction`, which uses the admissibility of the
restriction. `FiniteRankEnd.trace_comp_of_hasNoetherianRange`, applied to $S$
and $\pi(r)$, gives
$$
\operatorname{tr}(\pi(r)\circ S)=\operatorname{tr}(S\circ\pi(r))
=\operatorname{tr}\bigl(\pi_H(f)\circ(A\circ\pi(r))\bigr),
$$
which is the twisted distribution of the restricted representation with operator
$A\circ\pi(r)$ at $f$, again by `BaseChange.twistedDistribution_apply`.

## Hypotheses used

The proof uses no finite-index or compactness hypothesis on $H$ and no
equivariance property of $A$. Admissibility on $G$ only serves to form the
left-hand distribution. Admissibility on $H$ supplies the finite rank needed for
cyclicity. Left invariance of $\mu$ is used in Step 2 and the identification
$\nu=\mu|_H$ in Step 1.
