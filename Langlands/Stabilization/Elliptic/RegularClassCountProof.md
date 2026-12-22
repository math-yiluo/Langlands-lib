# Counting rational classes for a maximal torus by duality

`Langlands.Stabilization.Elliptic.regularClassCount` proves
[`RegularClassCountStatement`](RegularClassCount.md). It is
`regularClassCount_of` applied to the Library proofs
[`regularTorusQuotient`](RegularTorusQuotientProof.md) of
[`RegularTorusQuotientStatement`](RegularTorusQuotient.md) and
[`kottwitzBoundary`](KottwitzBoundaryProof.md) of
[`KottwitzBoundaryStatement`](KottwitzBoundary.md); `regularClassCount_of`
itself takes these two statements as hypotheses. This follows Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), §9.6, pp. 394–395,
`kottwitz-1986-elliptic-singular-terms`: the passage from (9.6.2) to (9.6.3)
and the remark after (9.6.4) on the quotient of (9.6.3) by
$|\mathfrak K(T/F)|$.

Let $G$ be connected reductive over a number field $F$ with simply connected
derived subgroup, $T\subset G$ a maximal torus and $Z=Z(\widehat G)$. Write

$$R=\ker[\ker^1(F,T)\to\ker^1(F,G)],\qquad
C=\operatorname{coker}[\ker^1(F,Z)\to\ker^1(F,\widehat T)].$$

The only hypothesis of the statement is `TorusShaDualityStatement`, the
functorial torus duality of Kottwitz (1984), (3.4.5.1), p. 622.

## The torus quotient

`RegularTorusQuotientStatement` supplies a torus $D$, a quotient
$q\colon G\to D$, a morphism $p\colon T\to D$ with `groupHom p` equal to the
inclusion of $T$ followed by $q$, a Galois equivariant integral isomorphism
$e\colon X_*(T)/\operatorname{im}X_*(T_1)\simeq X_*(D)$ with
$e(\bar x)=p_*x$, and triviality of the fibre of
$\ker^1(F,G)\to\ker^1(F,D)$ over the trivial class.

`hasseKernel_map_comp` is the functoriality
$(f\circ g)_* = g_*\circ f_*$ of `NumberFieldHasseKernel.map`. On a class
represented by a cocycle $\xi$ both sides are represented by the same
cocycle, since `Cocycle.map` composes the values with the two group
homomorphisms one after the other.

For $x\in\ker^1(F,T)$ this gives $p_*x=q_*(i_*x)$, where $i$ is the
inclusion. If $i_*x$ is trivial then so is $p_*x$, by `map_trivial`; the
converse is the trivial fibre of $q_*$. Hence $R$ is the kernel of
$p_*\colon\ker^1(F,T)\to\ker^1(F,D)$, as in Lemma 4.3.1 of Kottwitz (1984),
pp. 623–624, used on p. 394.

## Duality

`TorusShaDualityStatement` is applied to $p$, with $M=X_*(T)/\operatorname{im}X_*(T_1)$
carrying `centreAction`, the isomorphism $e$, and the dual map
`centreToTorusRep`, which precomposes a complex character with the
projection $X_*(T)\to M$. The required compatibility
$f(\chi)(x)=\chi(e^{-1}(p_*x))$ holds since $e^{-1}(p_*x)=\bar x$. The
statement yields finiteness of $\ker^1(F,\widehat T)$ (`TorusSha`) and
bijections

$$u\colon\ker^1(F,T)\simeq\operatorname{Hom}(\ker^1(F,\widehat T),\mathbb C^\times),\qquad
v\colon\ker^1(F,D)\simeq\operatorname{Hom}(\ker^1(F,Z),\mathbb C^\times)$$

with $v$ sending the trivial class to the trivial character and
$v(p_*x)(b)=u(x)(\widehat p_*b)$. Here $\widehat p_*$ is `centreToTorusSha`,
whose underlying cohomology class is by definition the one required by the
adjointness clause.

Since $v$ is injective and $v(\text{trivial})=1$, the class $p_*x$ is trivial
exactly when $v(p_*x)(b)=1$ for every $b\in\ker^1(F,Z)$, that is, when $u(x)$
is trivial on the image of `centreToTorusSha`. Thus $u$ restricts to a
bijection of $R$ with the characters of $\ker^1(F,\widehat T)$ trivial on that
image (`Equiv.subtypeEquiv`).

## Characters of the cokernel

`charactersTrivialOnRange` identifies, for any homomorphism
$f\colon A\to B$ of abelian groups, the complex characters of $B$ trivial
on $f(A)$ with the characters of $B/f(A)$: a character trivial on the
range descends along `QuotientAddGroup.lift`, and a character of the quotient
pulls back along the projection.

Composing gives $R\simeq\operatorname{Hom}(C,\mathbb C^\times)$. The group $C$ is
finite as a quotient of the finite group $\ker^1(F,\widehat T)$, so its
character group is finite with $|C|$ elements by `AddChar.card_eq`. Hence $R$
is finite and $|R|=|C|$.

## The elliptic ratio

When $T$ is elliptic, `KottwitzBoundaryStatement` gives

$$\frac{|C|}{|\mathfrak K(T/F)|}=\frac{\tau_1(G)}{\tau_1(T)},$$

with both factors `Coefficient.tauOne`. Substituting $|R|=|C|$ gives the last
assertion of the statement.
