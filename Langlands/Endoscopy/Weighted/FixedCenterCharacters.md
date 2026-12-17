# Integral images in the character lattice of a connected fixed centre

On pp. 170–171 of §6.3 Waldspurger compares two character images with
coroots modulo action differences and Levi directions. Here `E` is the
based datum for $M'_\epsilon$, `s` its action through a common finite
group $\Gamma$, and $Y=E.Y$. Define

$$
 W=(1-\Gamma)Y_{\mathbb Q}+\langle\check\Sigma_E\rangle_{\mathbb Q},
 \qquad X=\operatorname{im}(Y\longrightarrow Y_{\mathbb Q}/W).
$$

`FixedCenterCharacters.relations` is $W$, `project` is the displayed
map and `restrict` is its corestriction to `X`. This realizes the
quotient by $Y\cap W$, including saturation. The code makes $X$ free
by finite generation and torsion freeness in a rational vector space.
The geometric identification with the connected fixed centre is a
separate step.

`CorootCharacterImagesStatement` takes the based data $A,B$ of the
nonstandard pair and the corresponding `LeviPair` $M$. It assumes
an equivariant injection $a:A.Y\to Y$ taking the first Levi coroots
onto the coroots of $E$. The second map $b:B.Y\to Y$ is integral and
agrees after rationalization with $a_{\mathbb Q}j_*^{-1}$. In the
geometric application it comes from pulling characters back along
$\widehat\tau_{\mathrm{ad}}$. Write $S_1,S_2$ for the `image` of the
two integral coroot lattices in $X$ using $a,b$ respectively.

The conclusion is an injection of $S_1+S_2$ into the second rational
cocharacter space modulo `M.relations`. It takes the two subgroups
onto `M.S₁` and `M.S₂`. Thus the first lattice is transported by
$j_*$ when expressed in the second space. Only the sum is used because
$Y$ may have other central directions.

The assertion is derived from the rational quotient description.
An equivariant rational injection admits an equivariant retraction
by averaging a linear retraction over the finite group. This permits
passage to coinvariants without losing injectivity. The Levi spans
correspond by the hypothesis on $a$ and `M.coroots`. Restricting the
inverse on the resulting image gives the asserted direction.

Source `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§6.3 p. 170 after (20) through the description of $S_1$ as a quotient
of $R_1$ on p. 171. The statement concerns the two images and makes
no claim about the printed index ratio.
