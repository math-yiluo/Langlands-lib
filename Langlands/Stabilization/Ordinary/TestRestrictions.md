# Test spaces for ordinary stabilization

Arthur, *A stable trace formula III. Proof of the main theorems*, §§2–5,
uses restrictions both on single factors and on the space of global tests.
`Langlands.Stabilization.Ordinary.TestRestrictions` gives their linear algebra
for supplied complex spaces and maps. It leaves the construction of the Hecke
spaces, orbital integrals, constant terms and stable image to the application.

## Local conditions

For a finite place as on pp. 27–28, use the unipotent basis
$R=R_{\mathrm{unip}}(G_v,\zeta_v)$, its parabolic subset `par`, and the
central translates $z\in Z(\overline G_v)$. Write `orb z r` for the linear
form $f_v\mapsto f_{v,G}(zr)$. Taking the intersection of its kernels over
all $z$ and $r\in s$ gives `unipotentKernel orb s`.
`localDoubleZero orb` uses all of $R$, and `localZero orb par` uses just
`par`. Thus $\mathcal H_v^{00}\subseteq\mathcal H_v^0$ by restriction of
quantifiers. This uses Arthur's orbital integral description. The equivalence
with vanishing near the center and the deduction of vanishing on the
parabolic part of the extended endoscopic basis on p. 36 are separate facts.

At any place, `cuspidal constantTerm contains` imposes $f_{v,L_v}=0$ for
all $L_v$ that contain no $G_v$-conjugate of $M_v$ (p. 24). It is the entire
space if every `contains l` holds.

## Global conditions

Let `p` be the multilinear product of local tests over $V$. Write `C` for
the family of local $M$-cuspidal subspaces, `K` and `D` for the local
superscripts $0$ and $00$ where used, $F=V_{\mathrm{fin}}$, and `U` for the
unstable subspace in the quasisplit case. The following expressions use
submodule intersection `⊓`.

| Space | Expression |
| --- | --- |
| $\mathcal H_M$ | `twoPlace p C` |
| $\mathcal H_M^{\mathrm{uns}}$ | `twoPlace p C ⊓ U` |
| $\mathcal H^0$ | `globalZero p S K` |
| $\mathcal H_M^0$ | `twoPlaceZero p C S K` |
| $\mathcal H_M^{\mathrm{uns},0}$ | `twoPlaceZero p C S K ⊓ U` |
| $\mathcal H_M^{00}$ | `globalDoubleZero p (twoPlaceZero p C S K) F D` |
| $\mathcal H_M^{\mathrm{uns},00}$ | `globalDoubleZero p (twoPlaceZero p C S K ⊓ U) F D` |

`twoPlace` spans products with two distinct cuspidal places (p. 24).
`globalZero` spans products with the local condition at each place in `S`.
Equation (3.10) on p. 39 displays the product over $V$ with the local
superscript $0$ on its factors, defined on pp. 27–28 for finite places.
One can take `S` to be all finite places, whereas condition (i) on p. 71
uses $V_{\mathrm{fin}}(G,M)$. The parameter is explicit. Increasing `S`
shrinks the space by `globalZero_antitone`, with no equality assumed.
`twoPlaceZero` intersects the two spans as on p. 40. On p. 45 the product
itself must belong to the relevant space with superscript $0$, with at
least one finite factor in $\mathcal H_v^{00}$. `globalDoubleZero` takes
the span of these products.

The span criterion `products_le` reduces inclusion to membership for each
generator. It gives the monotonicity lemmas and `globalDoubleZero_le`.
`mem_restricted` puts a product satisfying the factor conditions and the
global constraint into the smaller span directly. One may take `U = ⊤` for
the ordinary comparison. `twoPlace_eq_top` uses spanning by products and
two specified distinct places with unrestricted cuspidal spaces.
