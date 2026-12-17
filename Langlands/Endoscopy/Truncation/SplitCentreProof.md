# Split-centre characters of truncation and weighted pullbacks

`Langlands.Endoscopy.Truncation.splitCentre` proves
[`SplitCentreStatement`](SplitCentre.md). Write $A=G(\mathbb A_F)$, let $\Gamma$ be the
image of $G(F)$ and let $Z$ be the canonical positive split centre. By `isSection_iff`,
a section with character $\chi$ is a function $f$ on $A$ satisfying
\[
  f(rx)=f(x),\qquad f(zx)=\chi(z)f(x)\qquad(r\in\Gamma,\ z\in Z).
\]
The first equation is the defining condition on `RationalPullback.Functions` with
trivial coefficient action. The second is `RationalPullback.TransformsBy`.

## Descent

For $\chi=1$ the two equations give invariance under $Z\vee\Gamma$.
Indeed, `canonicalSubgroup_le_center` makes $Z$ normal, so every element of the
join has the form $zr$. Applying the two equations successively gives $f(zrx)=f(x)$.
In `isSection_one_iff_descends`, `LeftCosetSpace.lift` therefore gives a function on
$Z\Gamma\backslash A$, unique because the quotient map is surjective. Conversely,
left multiplication by any member of the join preserves each quotient class.
Restricting this observation to the two subgroups gives both equations for the
pullback of a scalar function.

## Truncation

`truncation_rightTranslate_canonical` writes $z\in Z$ as the image of a positive
point of the chosen split component of $G$ using `canonicalSubgroup_eq_imageSubgroup`.
The embedding of this component factors through the given maximal split torus by
`IsSplitComponent.exists_commFactor_of_isMaximalSplitTorus`. The composite is central,
so [central translation for truncation](../../Global/ArthurTruncationCentralTranslation.md)
applies. The height shift is annihilated by every simple relative root, which leaves
the cutoffs unchanged, and the constant terms commute with right translation.

For $R_z f(x)=f(xz)$, centrality gives $R_z f=\chi(z)f$. Thus `isSection_truncation`
obtains, for every parameter $p$,
\[
 (\Lambda^p f)(zx)=(\Lambda^p f)(xz)=\Lambda^p(R_z f)(x)
   =\chi(z)(\Lambda^p f)(x).
\]
The last equality uses `truncation_const_mul`, which moves a scalar through the
constant-term integral, the unconditional coset sum and the finite parabolic sum.
`Idempotence.truncation_rational_mul` gives rational invariance using the generic
cocharacter. These are pointwise identities for the total operations and require
no convergence assertion for $f$.

## Pullback and the two compositions

Let $b$ be the adelic map of the scheme automorphism $e$. Applying
`map_mem_canonicalSubgroup` to $e$ and its inverse proves $b(z)\in Z$ if and only
if $z\in Z$. Write $\beta:Z\to Z$ for the restriction. For continuous $\omega$ and
$\chi$, `existsUnique_carriedCharacter` constructs the continuous character
\[
  \chi'=((\omega|_Z)\chi)\circ\beta.
\]
The condition `CarriesCharacter` determines its value at every $z$ by taking
$z'=\beta(z)$, giving uniqueness.

For $Uf(x)=\omega(b(xa))f(b(xa))$, the image of $r\in\Gamma$ under $b$ is rational
by `rationalImage_le_rationalSubgroup`. Hence $Uf(rx)=Uf(x)$ since $\omega$ is
trivial on $\Gamma$. For any $\chi'$ satisfying `CarriesCharacter`,
`isSection_weighted` uses $b(zxa)=b(z)b(xa)$ to obtain
\[
 Uf(zx)=\omega(b(z))\chi(\beta(z))Uf(x)=\chi'(z)Uf(x).
\]
Applying truncation to this section gives the character $\chi'$ for $\Lambda^p Uf$.
Applying the same pullback calculation to $\Lambda^p f$ gives it for $U\Lambda^p f$.
The two conclusions concern the character of each output and do not assert equality
of the operators.
