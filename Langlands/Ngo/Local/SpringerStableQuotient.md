# A stable lattice for the Springer counting quotients

`SpringerStableQuotientStatement` relates the geometric component lift
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.4,
Proposition 3.4.1 (p. 43), to the counting conditions in §8.1,
Hypothesis 8.1.9 (p. 138).

Use a Springer comparison in good characteristic and a generically regular
parameter over an algebraic closure of a finite field $k$. Take a finite
type presentation of the local Picard functor, a projective presentation
of the Springer fibre with reduction $R$, and a lift $l$ of the free
component quotient by a finitely generated torsion-free abelian group
$\Lambda$.

Suppose a projective presentation over $k$ has reduction $U$ with an
action of a locally finite type commutative group scheme $J$. Assume
an isomorphism $U_{\bar k}\simeq R$ and a homomorphism
$r:\Lambda\to J(\bar k)$ whose translations on geometric points agree
under this isomorphism with those of $l$. The image of $r$ in the
geometric component group of $J$ must have finite index. The choice of
$r$ need not have Frobenius-stable image.

Then the component group is finitely generated, geometric stabilizers
are quasi-compact, and a discrete subgroup admits both group and orbit
quotients of finite type. Moreover, there is a finite-index subgroup
$H\leq\Lambda$ for which $r(H)$ is a Frobenius-stable component lattice
represented by a discrete subgroup of $J$. Its orbit quotient over $k$
is a proper reduced scheme with étale surjective quotient map.

The refinement uses the torsion kernel of the component projection to
put a power of a stable lattice inside the chosen image. The geometric
input for descent is the quotient by $H$ in `SpringerSublatticeStatement`.
The conclusion is conditional on the finite-field model and the specified
comparison of translations.
