# Continuing the raw comparison in the section charts

`Langlands.Endoscopy.CoTempered.MainDiagram.rawContinuation` proves
[`RawContinuationStatement`](RawContinuation.md). It gives the restriction
identity for the unnormalized operators in Step 3 of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Theorem 6.5.1, pp. 115–116 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The comparison holds on a punctured neighborhood of zero under the stated
convergence and regularity hypotheses.

## On the convergence region

Apply [`radicalComparison`](RadicalComparisonProof.md) to the common
coordinate space $N$ with representatives $n$ and $u_0(n)$. The condition
$u_0(n)n^{-1}\in M\cap N_0$ and the two pushforward formulas ensure that
the quotient homeomorphism carries $\nu$ to $\nu_0$.

Write $i_t,i'_t$ for the left and right inclusions at parameter $t$.
For $t$ in the given punctured neighborhood of $z$, choose a realization
`C` of both integrals. Apply [`rawIntegral`](RawIntegralProof.md) to the
section `C.source f` in the maximal model. The compatibility `C.include_left`
puts the other input in the form `C.source₀` applied to $i_t f$.
The inverse source equivalences in the two integral formulas now cancel.
By `C.include_right`, both outputs are in the image of `C.target₀`.
Its injectivity gives
$$
 J_{0,t}(i_t f)=i'_t(J_t f).
$$
The choice of realization can vary with $t$.

## Continuing one coefficient at a time

Denote the source and bottom charts by $S_t$ and $T_t$. For a fixed
section $x$ in the source at zero and an algebraic dual functional $\ell$
on the bottom target at zero, consider the difference
$$
 D(t)=\ell\bigl(T_t J_{0,t} i_t S_t x\bigr)
      -\ell\bigl(T_t i'_t J_t S_t x\bigr).
$$
By `RawRegular` both terms are meromorphic on $\mathbb C$. The identity
above gives a zero germ for $D$ off $z$, so its meromorphic order at $z$
is infinite. In `coefficient_eq`, connectedness of $\mathbb C$ propagates
this order to every $s$ by
`MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`. Thus $D$
vanishes on a punctured neighborhood of $s$. At a point of continuity of
both terms, uniqueness of the limit gives $D(s)=0$.

Take $s$ in the common punctured neighborhood of zero where all coefficients
are continuous and `Raw.Multiplied` holds. Each section $f$ at $s$ equals
$S_s x$ for some $x$. The preceding argument applies there for every
$\ell$, so `Module.forall_dual_apply_eq_zero_iff` gives equality in the
bottom chart. Injectivity of $T_s$ recovers the restriction identity.
The operators $J_s,J_{0,s}$ themselves now witness `Fiber.RawComparison`,
with the two factorization formulas supplied by `Raw.Multiplied`.
This step requires neither division by the multipliers nor their values at zero.
