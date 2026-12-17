# Weighted forms in hyperspecial coordinates

`Langlands.Endoscopy.Weighted.Unramified` gives a common linear model for
the two sides of the unramified weighted identity. The source is
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), II.4.1–3 and the statement in II.4.4, pp. 300–304
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Ordinary and transferred forms

For orbital tests `A`, the argument of `Form A` belongs to the algebraic
dual of `A.Q`, the quotient of tests by the joint kernel of the orbital
integrals. The Haar frame of `A` identifies the chosen Levi measure with
one. The intended domain is the subspace of geometric distributions.
Linear maps on this subspace can be extended to the full dual by choosing
a complement. The formulas used on geometric distributions require the
intermediate maps to land in the prescribed subspaces.

`UnitVolume` specifies Haar measure of mass one on a compact open subgroup
$K$. For `Ordinary`, a point $x$ of the twisted space normalizes $K$ and
`coset` is $\widetilde K=Kx$. The ordinary term of II.4.1 is
$$r(\gamma)=J_{\mu}(1_{\widetilde K})(\gamma).$$
Here $J$ is supplied as a linear family. Only its specialization to this
measure and this test is used. The test coordinate also allows an algebraic
extension from the usual test space. In the unramified application $K$
and $\widetilde K$ must be hyperspecial, the Levi must be in good position,
and $J$ must realize the weighted orbital integral with the specified
measure on the real relative apartment. Compact openness alone does not
imply these properties.

With `A` ordinary and `B` stable, the map on tests is
$T:A.Q\to B.Q$. `Ordinary.transferred` is $r\circ T^*$, so the argument
on the stable side has the same Haar coordinates as in the endoscopic sum.
Transfer factors, including scalars in the matching rows, enter through
$T$. There is no additional scaling of its transpose.

## Auxiliary choices and recursion

`Auxiliary` records the pullback of one ordinary contribution to the
common stable Levi dual. The chosen linear lift includes the identification
by auxiliary transfer factors and a lift out of the character quotient.
For central translation $\tau_c$, lift $l$, and unramified character
$\chi$, `Auxiliary.average` evaluates
$$R(\delta)=\int_C \chi(c)^{-1}r_{\rm aux}(\tau_c l(\delta))\,dc.$$
This is the inverse-character prescription on p. 301, applied to an
ordinary summand. The measure gives mass one to the specified compact open
subgroup of $C$. Integrability is explicit and gives additivity by the
integral of a sum. The scalar identity follows by pulling the scalar
outside the integral. One may first project to the geometric subspace
when extending the lift, so integrability need only be established on that
subspace. With trivial $C$ the formula allows ordinary restriction to the
stable subspace.

The convention for `Tower` is to keep each occurrence of a group in the
recursion as a separate node if its auxiliary choices differ. Write
$R_n$ for the resulting ordinary contribution pulled back along the path
to $n$. On a path involving successive central extensions, using a single
`Auxiliary` requires compatible lifts and translations realizing the
iterated average, for instance by integration over a product when the
identifications and Fubini's theorem apply. This realization, independence
of choices and compatibility of the apartment measures are separate
geometric requirements. The formulas here fix choices throughout.

`Tower.s` performs the subtraction of II.4.2(4) by well-founded recursion
on `dim`. At each node $n$ the formula is
$$s_n=R_n-\sum_{j\in P_n} i_{n,j}\,s_{\operatorname{child}(n,j)}.$$
Each child has strictly smaller dimension parameter. The finite type
$P_n$ is for the proper elliptic terms of the maximal datum, excluding
the identity. Finally `Tower.rE` is the II.4.3(1) sum
$$r^{\mathcal E}=\sum_{q\in I} i_q s_{\operatorname{root}(q)}.$$
This sum includes every elliptic lift of the specified Levi parameter,
including the identity when applicable. Both index families and rational
weights are inputs. Identifying them with the elliptic lifts and the
ratios of center indices, and identifying the chosen linear data with
local group integrals, are required for the source application. These
formulas alone assert no equality between the two sides of II.4.4.
