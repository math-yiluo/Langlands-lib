# Determinant classes in the elliptic trace fibre over the adeles: proof

`Langlands.Stabilization.Elliptic.SL2.adelicTrace` proves
[`AdelicTraceStatement`](AdelicTrace.md). Let $F$ be a number field,
$d\in F$ a nonsquare, $z=a+b\eta$ a norm-one element with $b\ne0$, and
$A=\mathbb A_F$, $\bar A=A\otimes_F\bar F$. Write $a,b,d$ also for their
diagonal images in $A$, so that
$$
 \gamma=\begin{pmatrix}a&b\\ db&a\end{pmatrix}\in\mathrm{SL}_2(A),
 \qquad a^2-db^2=1,
$$
and $b$ is a unit of $A$. All auxiliary lemmas of the module are private.

## Transporters over a commutative ring

Several steps hold over any commutative ring $R$ and follow the field case
in [`ConjugacyProof`](../../../Endoscopy/EllipticSL2/ConjugacyProof.md).
A transporter $g\gamma g^{-1}=\delta$ preserves the trace
(`Matrix.trace_units_conj`). An element of $\mathrm{GL}_2(R)$ of
determinant one lies in the image of $\mathrm{SL}_2(R)$
(`SpecialLinearGroup.range_toGL_eq_ker_det`). If $g$ and $k$ carry
$\gamma$ to $\delta$ and $\delta'$, then $h\delta' h^{-1}=\delta$ exactly
when $g^{-1}hk$ commutes with $\gamma$. Hence
$\det g\equiv\det k$ modulo the determinants of the commutant of $\gamma$
in $\mathrm{GL}_2(R)$ if and only if $\delta$ and $\delta'$ are conjugate
in $\mathrm{SL}_2(R)$. Choosing one transporter for each point of the
trace fibre gives the label. The value at **every** transporter follows
from this comparison with $\delta'=\delta$. Surjectivity uses
`GeneralLinearGroup.det_surjective` and the point $g\gamma g^{-1}$, which
has determinant one.

The commutant is identified by `commute_toGL_embed_iff` from
[`RegularProof`](../../../Endoscopy/EllipticSL2/RegularProof.md). That
lemma holds over a commutative ring when the imaginary coordinate is a
unit. It applies to the scalar extension `mapTorus (diagonal F) d z`,
whose embedding is $\gamma$ by `embed_map`. The invertible matrices
commuting with $\gamma$ are therefore the matrices $M_d(w)$ of units $w$
of $B=A[\eta]/(\eta^2-d)$. Their determinants are the norms $N_{B/A}(w)$
by `det_matrix`. This is the subgroup $N$ of the statement.

## The trace fibre is one GL₂ orbit

Let $\delta=\left(\begin{smallmatrix}\alpha&\beta\\ \gamma'&\varepsilon
\end{smallmatrix}\right)\in\mathrm{SL}_2(A)$ have trace $2a$. For
$y=(s,t)$ the matrix $G$ with columns $(\delta-a)y$ and $by$ satisfies
$G\gamma=\delta G$. The entry identities follow from
$\alpha+\varepsilon=2a$, $\alpha\varepsilon-\beta\gamma'=1$ and
$a^2-db^2=1$. Its determinant is $b\,Q(s,t)$ with
$$
 Q(s,t)=-\gamma's^2+(\alpha-\varepsilon)st+\beta t^2 .
$$
The private definition `form` is $Q$. If $Q(s,t)$ is a unit, then $G$ is
invertible (`Matrix.nonsingInvUnit`) and transports $\gamma$ to $\delta$.
The discriminant of $Q$ is
$$
 (\alpha-\varepsilon)^2+4\beta\gamma'=(\alpha+\varepsilon)^2-4
 =4db^2 ,
$$
the diagonal image of the nonzero element $c=4db^2$ of $F$.

The test vectors $e_1,e_2,e_1+e_2$ give $Q=-\gamma',\ \beta,\
-\gamma'+(\alpha-\varepsilon)+\beta$.

* In any field in which the discriminant is nonzero, one of these three
  values is nonzero. If $\beta=\gamma'=0$, the third value
  $\alpha-\varepsilon$ has nonzero square.
* For a valuation $w$, suppose that $w(\beta),w(\gamma'),
  w(\alpha-\varepsilon)\le1$ and that the discriminant has valuation $1$.
  Then one of the three values has valuation $1$. Otherwise all three
  have valuation $<1$, hence so has $\alpha-\varepsilon$. Since
  $w(4)\le1$, the discriminant would also have valuation $<1$.

At each finite place $v$ the lemma `exists_local_choice` picks one test
vector. Its value is nonzero, and it is a $v$-adic unit whenever the
entries are integral at $v$ and $c$ is a $v$-adic unit. At an infinite
place a test vector with nonzero value is chosen. The coordinates are $0$
or $1$, hence integral at every finite place. With the archimedean
coordinates they define adeles $s$ and $t$; the finite parts are built by
`RestrictedProduct.mk`. The adeles $\beta$, $\gamma'$ and
$\alpha-\varepsilon$ are integral at almost every finite place. The element $c$ is a
$v$-adic unit at almost every finite place, by
`IsDedekindDomain.FiniteAdeleRing.isUnit_iff` applied to its diagonal
image. Thus $Q(s,t)$ is nonzero at every place and a unit at almost every
finite place. `Prod.isUnit_iff`, `Pi.isUnit_iff` and
`IsDedekindDomain.FiniteAdeleRing.isUnit_iff` then make it a unit of $A$.
This proves the second assertion of the statement. The converse direction
is the invariance of the trace.

## Geometric conjugacy

The map $A\to\bar A$ is injective by
`Algebra.TensorProduct.includeLeft_injective`, since $F\to\bar F$ is
injective and $A$ is flat over the field $F$. A conjugacy in
$\mathrm{SL}_2(\bar A)$ preserves the trace, so traces agree already in
$A$.

Conversely, let $g\gamma g^{-1}=\delta$ with $g\in\mathrm{GL}_2(A)$ and
put $D=\det g$. Choose $r\in\bar F$ with $r^2=d$ by
`IsAlgClosed.exists_pow_nat_eq`. Its image $\rho$ in $\bar A$ under the
inclusion of the right tensor factor is a unit with $\rho^2=d$, and $2$
is a unit of $\bar A$ because it is one in $F$. Put
$$
 p=\frac{D^{-1}+1}{2},\qquad q=\frac{D^{-1}-1}{2\rho},\qquad
 C=\begin{pmatrix}p&q\\ dq&p\end{pmatrix}.
$$
Then $C$ commutes with $\gamma$ and
$\det C=p^2-\rho^2q^2=(p+\rho q)(p-\rho q)=D^{-1}$. (Since
$\left(\begin{smallmatrix}0&1\\ d&0\end{smallmatrix}\right)$ has
eigenvalues $\pm\rho$, the eigenvalues of $C$ are $D^{-1}$ and $1$; the
proof uses only the determinant.) The matrix $gC$ has determinant one and
conjugates $\gamma$ to $\delta$ in $\mathrm{SL}_2(\bar A)$. This proves
the first assertion.

## Scope

The proof uses the full adele ring and the quotient by the norms from the
quadratic algebra $B$ over $A$, as in the statement. It does not compare
this quotient with the idèle norms of the quadratic field extension, and
it does not pass to the quotient by principal idèles.
