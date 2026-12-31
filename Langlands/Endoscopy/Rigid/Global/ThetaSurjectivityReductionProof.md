# Proof of the reduction from finite global evaluation to lattice comparison

Assume `TateLatticeH2Statement`. Fix an admissible tower, an extension
with distinguished finite projections and a finite discrete Galois module
$A$. Write $K$ for the algebraic closure of $F$ and $\Gamma$ for its
Galois group. Choose a locally constant normalized representative $c$ of
the given class in $H^2(\Gamma,A)$.

## A relative cocycle

By `exists_splitting` there is a tower stage with quotient $Q$, fixed field
$L$ and order parameter $n$ through which $c$ and the action on $A$ factor.
All character values lie in $L^\times$, and $n$ kills $A$. Use
`Splitting.presentation` to obtain a finite free lattice $X$ with character
map $x\mapsto\chi_x$ and permutation kernel. Write $q=\bar\sigma$ and
$r=\bar\tau$ for images in $Q$. Then
$\chi_{qx}(\sigma a)=\sigma(\chi_x(a))$. With $I$ denoting inclusion of
$L^\times$ into $K^\times$, the relative cocycle $a$ of `ThetaRelative`
satisfies
$$I(a(q,r)(x))=\chi_x(c(\sigma,\tau)).$$
Its normalization and cocycle law allow the application of the arithmetic
premise at this admissible stage.

## Comparison after enlargement of the places

The premise gives an enlarged admissible index $j$ with unchanged field,
quotient and order parameter. The finite projection at $j$ is distinguished,
so choose a simultaneous fundamental cocycle $z$ representing it in the
finite cup construction. Use the reference place $b$ selected by the
definition of the finite class, which exists by admissibility. The premise
applied to $z$ yields an equivariant degree-zero divisor map $d$ on $X$ and
a cochain $t$ with values in $\operatorname{Hom}(X,L^\times)$. Put
$$D=\prod_w I\big(z(q,r).\operatorname{ratio}(w,b)\big)^{d(x)(w)}.$$
For a cochain $V$ on $Q$ with values in $\operatorname{Hom}(X,K^\times)$
write $B(V)=V(q)(x)\,\sigma(V(r)(q^{-1}x))$. The comparison from the
premise, after applying $I$, is
$$\chi_x(c(\sigma,\tau))\,I(t(qr)(x))=B(It)\,D.$$
Here inclusion carries the action on the splitting field to the action of
$\sigma$.

Apply `exists_divisorLift` to $d$ and the presentation. The lift gives an
equivariant homomorphism $f$ from the finite band at $j$ to $A$ by
`evaluate` and `evaluate_smul`. Write $e$ for the finite cup cocycle
constructed from the ratio component of $z$ and $b$. The identity
`char_finiteCup` for the correction cochain $U$ gives
$$\chi_x(f(e(\sigma,\tau)))\,B(U)=U(qr)(x)\,D.$$
The product here is exactly the preceding $D$ by the definition of the
ratio component. Multiplying the first comparison by $U(qr)(x)$ and
substituting the second gives, for $C=(It)U$,
$$\chi_x(c(\sigma,\tau))\,C(qr)(x)=B(C)\,\chi_x(f(e(\sigma,\tau))).$$
The lemma `compare` performs these operations and invokes `descend_cochain`
to obtain a locally constant $g:\Gamma\to A$ satisfying
$$c(\sigma,\tau)g(\sigma\tau)=g(\sigma)\,\sigma(g(\tau))\,f(e(\sigma,\tau)).$$

## Passage to the extension

In `realize`, compose $f$ with projection to level $j$. This gives an
invariant homomorphism $\varphi$ from the global band, locally constant
because the projection is continuous with discrete target. For a representative
of the extension class let $e'$ be its finite projection. The classes of
$e$ and $e'$ agree. By the quotient relation there is a continuous cochain
$u$ at the finite level such that
$$e(\sigma,\tau)u(\sigma\tau)=u(\sigma)\,\sigma(u(\tau))\,e'(\sigma,\tau).$$
Applying $f$ and combining with the preceding identity shows that $g(f\circ u)$
is a locally constant comparison from $c$ to $f\circ e'$. By
`DiscreteH2.mk_eq_iff` the original class equals the transgression of
$\varphi$. This argument uses the distinguished finite projections alone.
