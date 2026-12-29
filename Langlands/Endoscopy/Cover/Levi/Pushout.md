# Pushing the torus L-group out along the connected centre

`LeviPushoutStatement` expresses the extension pushout of T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J. Math.
148 (2026), Definition 6.4.1(2), p. 1283, in terms of the crossed product used
in the proof of Lemma 6.4.3, pp. 1283–84, and Fact 6.4.4, p. 1284. The source
is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

## Coefficients

The input `A : DualExtension υ q S` specifies a topologically exact ordinary
extension $1\to D\to E\to W\to 1$ with a continuous splitting $s$ and an
equivariant identification of the characters of $P$ with $Z(D)$. Its action
on the centre factors through $q:W\to\Gamma$. We use the same construction
for the Galois form (take $q$ to be the identity) and after pullback to the
Weil group. The general statement allows arbitrary representations on abelian
groups $P,Y$ and any surjective equivariant map $f:P\to Y$.

For a pinned dual Levi take $D=\widehat M$, $P=\pi_1(M)$, $Y=X_*(M_{\rm ab})$
and $f$ induced by abelianization. In that setting the composite

$$ c=\texttt{A.center}\circ\texttt{analyticPull}(f)\colon
\widehat{M_{\rm ab}}\longrightarrow Z(\widehat M) $$

is the inclusion of the connected centre. The geometric identification of
these coefficients is separate. Keeping the two coefficient groups distinct
allows torsion in $P$.

## The universal property

Given a normalized locally constant cocycle $t$ with values in the characters
of $Y$, set $u=\texttt{adjointCocycle}(f)(t)$. The proposed pushout is
`CoveredLGroup A u`, with kernel inclusion $i$ and lifted section $\tilde s$.
`CoveredLGroup.Law` gives topological exactness, the factor set of the section
and transition maps for cohomologous cocycles. The factor is precisely
$c(t(qw,qv))$. The other map into the pushout is an injective continuous
homomorphism $J$ over $W$ from `weilPullback t q`, with formula
$J(z,w)=i(c(z))\tilde s(w)$.

The action of $W$ on $D$ is part of this change of kernel. Given continuous
homomorphisms $a:D\to X$ and $b:\texttt{weilPullback}\ t\ q\to X$ to any
topological group, require agreement on the original kernel and the same
conjugation action. Explicitly $b(z,1)=a(c(z))$, and whenever
$s(w)d=d's(w)$ in $E$ (using the ordinary inclusion), one has
$b(z,w)a(d)=a(d')b(z,w)$. The statement includes this conjugation relation
for $J,i$ and asserts the existence of a unique continuous homomorphism out
of the twisted group extending both $a$ and $b$. This formulation expresses
the equivariance implicit in the L-group extension. Forgetting the action and
forming a free product with amalgamation would lose the prescribed relation.
