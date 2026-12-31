# Normalizing primitive pairs by central translations

`TraceImage.ellipticReduction` proves
[`EllipticReductionStatement`](TraceImageFiniteness.md). It uses
`Generation.PrimitiveFiniteness` for the finiteness of the list. The
construction of the common central periods works independently of that
hypothesis.

Fix a source $M$ with admissible character over a nonarchimedean local
field of characteristic zero and full lattice coordinates $e$. Write $G$
for the group of rational points and $H:G\to\Gamma$ for the twisted height
followed by $e$. The height of the chosen origin is zero.

## Central lifts and the weight

Let $G^1$ be the common kernel of the norms of the rational characters of
$G$. By `CuspidalSupport.rationalCommonNormKernel_sup_center_finiteIndex`,
$n=[G:G^1 Z(G)]$ is a positive integer. Every $x\in\Gamma$ is $H(g)$
for some $g$. Write $g^n=az$ with $a\in G^1$ and $z\in Z(G)$.
`Plancherel.rationalNormLogarithm_ker` and `localHeight_apply` give
$H(a)=0$ on each fixed rational character, so $H(z)=nx$. The lemma
`central_lifts` chooses such a $z$ on each integral basis vector of
$\Gamma$ and extends by linearity to a homomorphism $c:\Gamma\to Z(G)$
with $H(c(x))=nx$.

For any unitary character $\psi$ of $\Gamma$, `phase_on_multiples` gives
a parameter $s$ with $\operatorname{phase}(nx,s)=\psi(x)$ for every $x$.
Indeed the integral basis $d_i$ furnished by `FullLattice` is also a real
basis of the ambient space. Assign $\arg(\psi(d_i))/n$ on these vectors
and take the class of the resulting real linear form. `phase_mk` gives
the equality on the basis. The two characters then agree on the integer
span.

In `weight`, let $q:\Gamma\to Q=\Gamma/n\Gamma$ be the quotient map.
The group $Q$ is finite since $\Gamma$ is finitely generated. Put
$$
 a(y)=\sum_{\chi\in\widehat Q}\chi(q(y)),\qquad p(y)=a(0)^{-1}a(y).
$$
By `AddChar.sum_apply_ne_zero_iff_eq_zero`, $a(y)$ is nonzero exactly
when $q(y)=0$. This gives the normalization at zero and the desired
support. The characters in this sum are unitary, so `phase_on_multiples`
with multiplier one puts every summand in the required span.

## Twisting the representatives

Let $\tau$ be a tempered pair whose ordinary representation is irreducible.
Apply the defining subquotient condition to the two identity maps to get a
unitary central character $\omega_\tau$. In `normalize`, use the phase
construction for $\psi(x)=\omega_\tau(c(x))^{-1}$ and the multiplier $n$.
Twist the ordinary representation by $g\mapsto\operatorname{phase}(H(g),s)$
and retain its operator at the origin. The character has open kernel by
local constancy of the height. `Weighted.twistedHeight_auto` gives its
invariance under the source automorphism, so the intertwining relation
persists. Unitarity of the twist preserves the invariant positive form.
The twisted ordinary representation is still admissible and irreducible,
so has finite length. To verify `TemperedConstituents`, `tempered_twist`
twists an arbitrary irreducible subquotient diagram by the inverse
character, uses the original temperedness condition, then applies
`isTemperedModCenter_unitaryTwist` with the original character.

The new pair $\sigma$ has trivial action of all $c(x)$ by construction.
`BaseChange.twistedDistribution_leftTranslate_of_smul` gives invariance
of its trace under left translation of tests by $c(x)$. Moreover any pair
in `twistClass e τ` with parameter $t$ lies in `twistClass e σ` with
parameter $t-s$, by `phase_add`. The same $c$ works for every pair.

## The visible span

The lemma `transport` conjugates the operator at the origin under a
representation equivalence. If the conjugated operator is $aT$, the trace
is $a$ times the twisted distribution with operator $T$, by
`BaseChange.twistedDistribution_eq_of_equivalent` and linearity in the
operator. There are two applications.

* For a nonprimitive irreducible pair, `FromSeries` supplies the equivalence
  with an induction at zero from a group of strictly smaller Lie dimension.
  The chart and series supply all the witnesses in `below`, hence the
  trace belongs to `proper`.
* For a pair in the twist class of $\sigma$, `trace_of_class` applies the
  equivalence with the ordinary twist of $\sigma$. The phase at the origin
  is one, so the resulting trace is a scalar multiple of `σ.traceAt e s`
  for the parameter $s$ of this equivalence.

For the given level $K$, enumerate the finite image of `twistClass e` on
primitive pairs with a nonzero $K$-fixed vector. Choose a normalized
representative as above for each element of that image. Each visible
generator is covered by one of the two applications, using the zero twist
to see that each primitive pair lies in its own class. The inclusion
follows by taking spans. Finally, if $p(y)\ne0$ then $y=nx$ and $c(x)$
is the required simultaneous central period.
