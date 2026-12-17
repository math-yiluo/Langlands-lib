# Trace of a twisted test on one fixed isotypic component

`Langlands.Endoscopy.TwistedDiscrete.fixedTrace` proves
[`FixedTraceStatement`](TwistedFixedTrace.md). The calculation applies to the
covariance law on p. 1204 of C. Mœglin and J.-L. Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, X.5.1, pp. 1203–1206
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The trace identity below is a Hilbert space deduction for an individual fixed
component. The additional terms involving proper Levi subgroups in X.5.1
are outside this calculation.

## Evaluation and the integrated action

Let $W$ be the irreducible model with action $\rho$ and $M$ the finite-dimensional
space of bounded intertwiners $T$ from $W$ into the ambient Hilbert space $H$
with values in $E$. The key identification in `existsEvaluation` is the
linear equivalence

$$e:W\otimes_{\mathbb C}M\longrightarrow E,\qquad e(w\otimes T)=T(w).$$

Normalize a nonzero vector of $W$ to obtain $w_0$. The space of values $T(w_0)$
is finite dimensional as the image of $M$. The inverse of `L2Factorization.lift`
identifies $M$ with this space of values. Tensor this identification with the
identity of $W$ and apply `multiplicityTensorEquiv`, which uses irreducibility,
unitarity and the assumed density of the span of all $T(w)$ in $E$. Lifting the
value $T(w_0)$ recovers $T$, giving the indicated evaluation formula.

Write $X$ for the action integrated against $f$ and $X_W=P_W X\iota_W$
for its compression. In `integratedEval`, extend $T$ to the bounded operator
$R=T P_W$ on $H$. Invariance of $W$ gives
$R\pi(g)\iota_W w=T\rho(g)w=\pi(g)T(w)$. The weighted orbit of $\iota_W w$
is Bochner integrable by `isometricActionIntegrand_integrable`. Passing $R$
through the integral by `ContinuousLinearMap.integral_comp_comm` gives
$X T(w)=T(X_W w)$. This value belongs to $E$, so projection onto $E$ returns
$e(X_W w\otimes T)$.

## The action on multiplicities

Define $B(T)=UTA^{-1}$. This operator is bounded with values in $E$ since
$U(E)\subseteq E$. To check intertwining in `existsMultiplicityAction`, use
surjectivity of $\theta$ and $A$ to test at $\theta g$ and $Aw$. The two
covariance laws yield

$$
 B(T)\rho(\theta g)Aw
 =\omega(g)UT\rho(g)w
 =\omega(g)U\pi(g)T(w)
 =\pi(\theta g)B(T)Aw.
$$

Composition is linear in $T$, so $B$ is an endomorphism of $M$.

## Computing the trace through a finite-dimensional space

The proof uses a single calculation for every bounded $Y$ on $H$ and linear
endomorphisms $L$ of $W$ and $B$ of $M$ satisfying $B(T)(Lw)=Y(T(w))$.
Let $j:S\hookrightarrow W$ include the given finite-dimensional subspace
containing the image of $X_W$. Regard $X_W L$ as a map $F:W\to S$.
The integral identity implies

$$D e(w\otimes T)=e(jFw\otimes B(T)),\qquad D=P_E X Y\iota_E.$$

By linearity this gives $D=ip$ with $p=(F\otimes B)e^{-1}$ and
$i=e(j\otimes 1_M)$, factoring through $S\otimes M$. Only $X_W$ needs to
land in $S$. In particular $L$ need not preserve $S$.

To justify cyclic permutation in `traceThroughFinite`, take the finite-dimensional
Hilbert subspace $R=\operatorname{im}i$ in $E$. Write $k:R\hookrightarrow E$
for inclusion, $i_R$ for $i$ with target $R$, and $q$ for $D$ with target $R$.
The bounded factorization $D=kq$ gives trace class and
$\operatorname{tr}(D)=\operatorname{tr}(qk)$ by `operatorTrace_finite_compression`.
On $R$, `operatorTrace_eq_linearMap_trace` identifies this with the linear trace.
Since $qk=i_R(pk)$, `LinearMap.trace_comp_comm'` gives the trace of
$(pk)i_R=pi$ on $S\otimes M$. This argument requires no topology on the
algebraic tensor product.

In `traceOnTensor`, the reversed product is $(Fj)\otimes B$. Hence
`LinearMap.trace_tensorProduct'` gives

$$\operatorname{tr}(D)=\operatorname{tr}_S(Fj)\operatorname{tr}_M(B)
=\tau(L)\operatorname{tr}_M(B).$$

For $Y=U$ and $L=A$ the required evaluation identity follows from the formula
for $B$. For every $c\ne 0$, linearity gives
$(c^{-1}B)(T)(cAw)=B(T)(Aw)=U(T(w))$, so applying the same calculation to
$cA,c^{-1}B$ leaves the product unchanged. Taking $Y,L,B$ all equal to the
respective identities gives trace class of $P_E X\iota_E$ and trace
$\tau(1)\dim_{\mathbb C}M$ by `LinearMap.trace_id`.
