# Constructing the relative character

`Langlands.Endoscopy.Cover.relativeCharacter` proves
[the comparison for two finite torus covers](RelativeCharacter.md) underlying
Kaletha, *Covers of reductive groups and functoriality*, §4.5, pp. 67–68.

For either finite cover, `TorusCoverAt` supplies the correspondence. Choose
a bounded representative of the given label. The ordinary cocycle of the
quotient and the evaluation formula of `TorusCorrespondenceAt` give
`HasFiniteParameter`. Any two characters with that parameter agree on the
image of the pseudo-universal cover by uniqueness in `WeilEvaluationStatement`.
For any point of the finite cover, lift its projection to the pseudo-universal
cover. Exactness expresses the point as a kernel translate of that image.
The two characters are genuine and hence agree on this translate as well.

On the fibre product of the two finite covers, the same argument uses two
kernel translates. The two translations are independent, since one can act by
$(\epsilon,1)$ and $(1,\delta)$ on a common lift. The prescribed restrictions
force equality on the entire fibre once two characters agree there on one lift.
This gives uniqueness for `HasRelativeParameter`.

For existence, choose cochains $r,u_1$ for the two labels by bounded lifting.
Given $k$ at the ratio label, form $z=k u_1/r$. Its differential is trivial
because $(t_r/t_x)t_x/t_r=1$. On a pair $(a,b)$ above $s$ define
$$I(a,b)=\chi(a)L(z)(s)/\mu(b).$$
This is a homomorphism with the required restrictions. It is continuous
because the projection of $R$ is an open quotient map by the exactness in
`TorusCoverAt`. The value of $L(z)$ for the ordinary cocycle $z$ and the
product and quotient rules of `WeilEvaluationStatement` give parameter
$r z/u_1=k$ on the common lift. This constructs $I$ for every $k$. Finally, for arbitrary
$r,u_1$ and characters with the three prescribed parameters, apply uniqueness
to this same formula and multiply by $\mu(b)$ to obtain the comparison.
