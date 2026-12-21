# The norm boundary isomorphism

`Langlands.Endoscopy.LocalDuality.normBoundary` proves
[`NormBoundaryStatement`](NormBoundary.md). Let $F$ have characteristic zero,
let $E/F$ be finite and let $K$ be a separable closure of $F$. Write
$\Gamma=\operatorname{Gal}(K/F)$, $W=\operatorname{Res}_{E/F}\mathbb G_m$
and $T=\ker(N:W\to\mathbb G_m)$. The unique multiplicative equivalence

$$
  F^\times/N_{E/F}(E^\times) \xrightarrow{\ \sim\ } H^1(F,T)
$$

with the specified graph sends the coset of $t$ to the class of a locally
constant left cocycle $z$ satisfying

$$
  i(z_\sigma)=w^{-1}\sigma(w), \qquad N(w)=t,
$$

where $i:T(K)\to W(K)$ is the kernel inclusion and we view $t$ in
$K^\times$. The proof derives the equivalence from the norm sequence on
geometric points. All three fields may lie in any common universe.

## Lifting a scalar and constructing the cocycle

`WeilGm.affineUnitsEquiv` identifies $W(K)$ with $(E\otimes_F K)^\times$.
Its naturality identifies the Galois action with the action on the right
tensor factor. The determinant norm `tensorNormUnits` is equivariant under
this action. By `WeilGm.norm_affineUnits` it computes the scheme norm on
these points. Thus `kernelPointsEquiv` gives `NormBoundary.norm_eq_one_iff`,
which says that $N(w)=1$ exactly when $w$ lies in the image of $i$.
The kernel inclusion is monic, so $i$ is injective.

Choose an embedding of $E$ in $K$, possible by separability. In the
coordinates indexed by all $F$-embeddings of $E$ in $K$, the norm is the
product. Placing $t$ in the chosen coordinate and $1$ elsewhere gives a
lift $w$. The Lean proof uses `TensorUnitShapiro.exists_tensorNorm_torsion_lift`
with exponent zero, for which the power condition holds for every unit.

For **any** such $w$, the element $w^{-1}\sigma(w)$ has norm one since
$\sigma(t)=t$. Take its unique preimage $z_\sigma$ under $i$. Equivariance
and injectivity of $i$ give $z_{\sigma\tau}=z_\sigma\sigma(z_\tau)$ by
cancelling $\sigma(w)$ in the product. The orbit map $\sigma\mapsto\sigma(w)$
is locally constant. Indeed, for a pure tensor $a\otimes b$, the stabilizer
of the algebraic coefficient $b$ is open in the Krull topology. Tensor
induction extends the assertion to sums, and a unit is determined by its
underlying tensor. Composing the orbit map with multiplication by $w^{-1}$
and a left inverse to $i$ proves local constancy of $z$.
`NormBoundary.exists_cocycle` records the construction for a specified lift.

## Independence of the lift and the kernel

The private predicate `Graph` expresses the two displayed equations and
the representative condition for abstract commutative groups. Specializing
it to $T(K), W(K), K^\times$ and the scalar map from $F^\times$ gives
`IsNormBoundary`. If $w'$ is a second lift, write $w^{-1}w'=i(a)$. Its
cocycle satisfies $z'_\sigma=a^{-1}z_\sigma\sigma(a)$, so the two classes
coincide. Products of lifts yield pointwise products of cocycles. These
facts give a homomorphism $\delta:F^\times\to H^1(F,T)$ whose graph is
precisely `IsNormBoundary`.

If $\delta(t)=1$, then $z_\sigma=a^{-1}\sigma(a)$ for some $a\in T(K)$.
Consequently $w/i(a)$ is a fixed lift of $t$. Conversely a fixed lift gives
the trivial cocycle. By `GaloisPoint.mem_range_extend_iff_algebraic`, the
fixed points of $W(K)$ are the extensions of $W(F)$. Under
`WeilGm.rationalUnitsEquiv` these come from $E^\times$.
`WeilGm.extensionUnitsEquiv_extend` identifies extension with inclusion
into the left tensor factor, and `TensorUnitShapiro.tensorNormUnits_left`
computes its norm as the scalar extension of $N_{E/F}$. Injectivity of
$F\to K$ now gives $\ker\delta=N_{E/F}(E^\times)$.

## Surjectivity and uniqueness

Let $c$ be a locally constant $W(K)$-valued cocycle. Its fibre over $1$
contains the fixing subgroup of a finite intermediate field $L$ since
$c_1=1$. Let $M$ be the normal closure inside $K$ of the compositum of $L$
and an embedded copy of $E$. Then $M/F$ is finite Galois and $c$ is still
trivial on $\operatorname{Gal}(K/M)$. By
`GaloisCocycleFiniteRecovery.value_mul` and `extend_value`, $c$ comes from
a cocycle of $\operatorname{Gal}(M/F)$ in $W(M)$. In tensor coordinates
`TensorUnitShapiro.exists_tensorCoboundary` trivializes this cocycle by
Shapiro and Hilbert 90 over $E$. The tensor formula $\sigma(b)/b$ equals
$b^{-1}\sigma(b)$ by commutativity. Extending $b$ to $K$ gives a point $w$
with $c_\sigma=w^{-1}\sigma(w)$ for all $\sigma$. This argument only needs
$E$ to embed in the finite Galois field used for recovery.

Apply this to $c=i\circ z$ for a locally constant representative $z$ of an
arbitrary class in $H^1(F,T)$. Taking norms gives $\sigma(N(w))=N(w)$,
so Galois descent gives $N(w)=t$ for some $t\in F^\times$. The graph
condition now identifies the given class with $\delta(t)$. The first
isomorphism theorem supplies the claimed multiplicative equivalence, and
the graph determines it uniquely because every quotient element is the
coset of a scalar.
