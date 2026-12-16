# The local Picard group of the linear affine Springer fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.6.1, printed p. 46, for $G=\mathrm{GL}(r)$: the group of
$\bar k$-points of the local Picard group $P_{\bar v}(J_a)$ is $E^\times/B^\times$.
Its action on the affine Springer fibre, described by $B$-lattices in $E$, is
multiplication of lattices by elements of $E^\times$.

## Statement

`Langlands.Ngo.LinearSpringer.SpringerPicardStatement` concerns a field $K$, a
matrix $\gamma$ over $K[[t]]$ with regular reduction, its characteristic
polynomial $P$ and a $K((t))$-linear isomorphism $\varphi:K((t))^n\to E$ with
`Intertwines P γ φ`, as in `SpringerLatticeStatement`. It asserts that there is
a group isomorphism $\Psi$ from the unit group of $E$ onto the centralizer
`centralizerGL` of $\gamma$ in $\mathrm{GL}_n(K((t)))$ such that

1. $\varphi(\Psi(e)\,v)=e\,\varphi(v)$ for all $e$ and $v$, so $\Psi(e)$ is
   multiplication by $e$ transported by $\varphi$;
2. $\Psi(e)$ lies in `integralGL K n` exactly when $e$ lies in
   `orderUnits P`, the image of $B^\times$;
3. $\varphi(\Psi(e)\,g\,K[[t]]^n)=e\,\varphi(g\,K[[t]]^n)$ for every $g$:
   under the dictionary of `SpringerLatticeStatement`, the centralizer acts on
   lattices by multiplication;
4. there is a bijection $\Theta$ from `localPicard γ` onto the quotient of
   $E^\times$ by `orderUnits P`, sending the class of $\Psi(e)$ to the class of
   $e$.

Since $\Psi$ is multiplicative, $\Theta$ is compatible with the products of
the two quotients. `localPicard γ` is the centralizer of $\gamma$ over
$K((t))$ modulo its integral elements, which is $J_a(K((t)))/J_a(K[[t]])$ when
$\gamma$ has regular reduction. So the statement says that this group is
$E^\times/B^\times$ and that it acts on the Springer fibre by multiplication.

## Relation to the source

As in `SpringerLatticeStatement`, Ngô's $\gamma_0=\epsilon(a)$ is replaced by
any $\gamma$ with regular reduction, and neither $r<p$ nor separability of $P$
is assumed.

## Mathematical justification

The isomorphism $\varphi$ makes $K((t))^n$ a cyclic $K((t))[x]$-module
isomorphic to $E$. The endomorphisms commuting with $\gamma$ are therefore the
multiplications by elements of $E$, and the invertible ones are the
multiplications by units. By `SpringerLatticeStatement`, applied to $g=1$,
$\varphi(K[[t]]^n)=B\,e_0$ for a unit $e_0$. Hence $\Psi(e)$ preserves
$K[[t]]^n$ if and only if $e\,B=B$, that is, $e$ and $e^{-1}$ lie in the image of
$B$. The map $B\to E$ is injective because $P$ is monic, so this means that
$e$ comes from a unit of $B$.
