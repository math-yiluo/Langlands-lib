# Proof of the cameral splitting calculation

`Langlands.Ngo.Local.cameralSplitting` proves
[`CameralSplittingStatement`](CameralSplitting.md). Let $K$ be algebraically
closed, $R=K[[t]]$, $F=K((t))$, $\Omega=F^{\mathrm{sep}}$ and
$I=\operatorname{Gal}(\Omega/F)$. A geometric toral point $x$ with
`HasFreeOrbit` determines the homomorphism $\pi:I\to W$ by
$i(x(f))=x(\pi(i)f)$ on toral functions $f$.

The choice of point and the tame image of inertia occur in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, (3.7.3) and the paragraph
following it on printed p. 47. Proposition 3.9.7 on p. 53 uses that choice
in describing the component group. The calculation here concerns the field
and the branch of the chosen point. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## The tame field

By `weylOrderUnit`, good characteristic gives finiteness of $W$ and
invertibility of $|W|$ in $K$. The kernel of $\pi$ is open by
`isOpen_ker_monodromy`. Thus `tameFactorization` gives a finite extension
$L=\Omega^{\ker\pi}$ of degree $n=|\pi(I)|$ with $n\ne 0$ in $K$.
Choose a primitive $n$th root of unity $\zeta$ in $K$. The theorems
`coordinates` and `generator` give tame coordinates $u^n=t$, the Galois
property of $L/F$ and a generator sending $u$ to $\zeta u$. It multiplies
the coefficient of $u^m$ in an integral series by $\zeta^m$.
Restriction `branchGalois` is surjective by
`AlgEquiv.restrictNormalHom_surjective`, so the generator lifts to $I$.

## Agreement on the normalization

For an arc with finite cameral algebra $C$ over $R$, let $B$ be the integral
closure of $R$ in $F\otimes_R C$. Suppose $r:B\to\mathcal O_L$ satisfies
[`IsCameralBranch`](CameralNormalization.md) for $x$. Write $p:C\to B$
for pullback and $y$ for `genericBranch r`. By `genericBranch_tmul`,
$y(a\otimes b)=a\,r(p(b))$ in $L$.

Let $j=1\otimes p:F\otimes_R C\to F\otimes_R B$. The generic comparison
$q:F\otimes_R B\to F\otimes_R C$ satisfies $qj=1$ by `generic_pullback`.
For $z\in B$, both $j(z)$ and $1\otimes z$ have image $z$ under $q$.
The assumed injectivity of $q$ gives $j(z)=1\otimes z$. Tensor induction
identifies the composite of $j$ and the scalar extension of $r$ with $y$.
Applying this extension to the equality proves $y(z)=r(z)$ in
`genericBranch_integral`.

## The Weyl orbit and inertia action

Write $\rho$ for the Weyl action on $F\otimes_R C$. If
$y\circ\rho(g)=y\circ\rho(w)$, evaluate at $1\otimes c_f$ where $c_f$
is `cameralFunction` applied to $f$. After inclusion into $\Omega$, the
branch equation gives $x(gf)=x(wf)$ for every toral function $f$.
Replacing $f$ by $g^{-1}f$ shows that $wg^{-1}$ fixes $x$. Uniqueness in
`HasFreeOrbit` at the identity of $I$ forces $wg^{-1}=1$, hence $g=w$.

For $i\in I$, restriction to $L$ and the branch equivariance equation give
$i|_L(r(z))=r(\pi(i)z)$ for $z\in B$. On a pure tensor, $i|_L$ fixes the
scalar from $F$ and `action_pullback` transports the action through $p$.
Tensor induction in `branch_equivariant` therefore gives
$i|_L(y(s))=y(\rho(\pi(i))s)$ for every $s\in F\otimes_R C$.
