# Rigidity of polynomial curves with common adjoint action

`Langlands.Endoscopy.Weighted.GradedNilpotent.regularCurveAdRigidity` proves
`RegularCurveAdRigidityStatement` from `AssociatedExponential`. Let $K$ be
algebraically closed with $3 < \operatorname{char} K$ and let $G$ be an affine
connected reductive group over $K$. Two polynomial curves $f,g$ in $G(K)$
with $f(0)=g(0)$ and $\operatorname{Ad}(f(a))=\operatorname{Ad}(g(a))$ for
all $a\in K$ coincide. The curves need not respect addition.

Choose polynomial representatives and take their quotient in the order
$q=fg^{-1}\in G(K[X])$. Then $q(0)=1$ and $\operatorname{Ad}(q(a))=1$ for
all $a\in K$. Choose a split pinning using
`exists_isMaximalTorus_isSplitTorus_of_isSepClosed` and `splitPinningExistence`.
Write $T$ for its split maximal torus.

## Vanishing on root coordinates

For a root $\alpha$, consider any coordinate $z\in K[G]$ of weight $\alpha$
under conjugation by $T$. The proof of `CurveRigidity.root_zero` uses the
dual-number calculation of `Ngo.ToralStabilizer.commute_constant` with the
tangent of the coroot $\alpha^\vee$. Indeed, $q(a)$ fixes this tangent,
so its constant lift to the dual numbers commutes with
$\alpha^\vee(1+\epsilon)$. Evaluating $z$ on the conjugate gives
$$
z(q(a)) = (1+2\epsilon)z(q(a))
$$
by `Lie.characterValue_cocharacterTangent_snd` and the root-coroot pairing.
Hence $z(q(a))=0$ since $2\ne 0$. As $K$ is infinite, the polynomial
$z(q)$ vanishes. Each root uses its own coroot, so there is no restriction
on the order of the Weyl group.

## Commutation with the whole torus

Extend $q$ to $B[X]$ for any commutative $K$-algebra $B$. Its conjugate by
an element of $T(B[X])$ agrees with it on coordinates of weight zero by
invariance and on root coordinates by vanishing. Both points reduce to the
identity modulo $X$, so their coordinate maps send the augmentation ideal
into $(X)$. The lemma `Ngo.ToralStabilizer.difference_mem_pow` now gives
agreement modulo $(X)^n$ for every $n$. Its induction uses that every other
weight space lies in the square of the augmentation ideal.
`CurveRigidity.polynomial_commute` takes $n=d+1$ to obtain equality of the
coefficients of degree $d$, valid even when $B$ has nilpotents.

For any map $K[X]\to B$, take the constant lift of a point of $T(B)$ and
specialize the equality at the image of $X$. This proves commutation on
every affine test. The relative affinization map gives commutation on
arbitrary test schemes since the torus is affine. Thus `CurveRigidity.factor`
can apply `maximalTorusCentralizer`, which identifies the centralizer functor
with the image of the torus. In particular $q$ comes from a single
$t\in T(K[X])$.

Each character of $T$ evaluates on $t$ to a unit of $K[X]$, hence to a
constant. By `IsSplitTorus.point_ext_characters` all specializations of $t$
equal its specialization at zero. Consequently $q(a)=q(0)=1$ for every $a$,
which gives $f=g$.
