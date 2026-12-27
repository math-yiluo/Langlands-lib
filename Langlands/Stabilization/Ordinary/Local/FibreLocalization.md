# Localization at a place of unchanged relative rank

`FibreLocalizationStatement` gives the lattice argument in Arthur,
*A stable trace formula III*, §7, Corollary 7.5, pp. 114–115.
It compares the component labels defined in `FibreLabel`.

Let $\Gamma$ act on a finite free integral lattice $X$ and preserve a
submodule $Y$. Let $\sigma:D\to\Gamma$ be a homomorphism of finite
groups. The restriction map `Elliptic.restrictDual` views a fixed
character of $X$ as a $D$-fixed character. It induces a homomorphism
$$
\pi:\mathcal K_\Gamma\longrightarrow\mathcal K_D
$$
on the component groups after quotienting by the respective fixed
annihilators of $Y$. The map is injective if
$\operatorname{rank}Y^D=\operatorname{rank}Y^\Gamma$.
If $D$ acts trivially on $X$, then $\mathcal K_D$ is trivial, regardless
of the ranks.

For the application, take the cocharacter lattice of $T$, its coroot
lattice for $G$, and the decomposition subgroup in a splitting field.
The rank of the invariant coroot lattice measures the dimension of the
relative split space. Indeed the rational cocharacter space is the direct
sum of the central space and the span of the coroots, equivariantly for
the splitting group. Thus the rank equality is the lattice form of the
dimension condition on p. 114. The statement uses this lattice condition
directly. It implies that a nonidentity global label remains nonidentity
at those places, which therefore cannot be completely split.
