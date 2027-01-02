# The Noetherian syzygy argument for smooth representations

`Langlands.SmoothRep.finiteProjectiveModelOfDimension` proves
`FiniteProjectiveModelOfDimensionStatement` from `RegularResolution`.
Let $H$ be a locally compact totally disconnected Hausdorff group. Suppose
the smooth complex representation category is Noetherian in Renard's sense.
For $X$ finitely generated over $\mathbb C[H]$ with projective dimension at
most $d$ in this category, the proof constructs a resolution by finitely
generated projectives that vanishes above $d$. In Lean the resolution is
an `InjectiveResolution (op X)`. Taking opposites turns each injective term
back into a projective in the full smooth category.

The motivation comes from Bernstein–Rumelhart, *Representations of p-adic
Groups* (1992), IV, §4.2, remark after the proof of Theorem 29, and §5.1,
p. 99. The remark points to Noetherianity for finite generation, since the
building construction can give infinitely generated terms. The application
in §5.1 uses a finite resolution with terms of finite type. The general
implication here derives such a resolution from the two hypotheses on the
category and the dimension of $X$. It does not establish a numerical
dimension bound for any particular group.

## Epimorphisms from finitely generated projectives

For a compact open subgroup $K$ of $H$, `smallFixedVectorGenerator_projective`
proves projectivity of the resized permutation module $\mathbb C[H/K]$ in
the full smooth category. Its coset space need only be small in the chosen
carrier universe. A map from this module is determined by the $K$-fixed
image of the identity coset, by `smallFixedVectorLift_eval`. Given an
epimorphism, `epi_iff_surjective` and `Compact.fixedVectorSurjectivity`
lift that image to a fixed vector in the source by compact averaging.
`smallFixedVectorLift` extends this vector to the required map.

For a finitely generated $X$, `exists_epi_smallFixedVectorGenerator` takes
a finite generating set for the actual $\mathbb C[H]$-module. Smoothness and
van Dantzig's theorem give a compact open subgroup $K_i$ fixing each
generator $x_i$. Sending the identity coset of each summand to $x_i$ gives
a map from the direct sum of the permutation modules. Its group-algebra
linear range contains the generating set and therefore equals the entire
module. The argument also allows an empty generating set.

## Splicing on the opposite side

The auxiliary lemma `prepend_injective` works in any abelian category.
Given a short exact sequence $0\to U\xrightarrow{f}J\xrightarrow{g}V\to 0$
with $J$ injective and an injective resolution $V\xrightarrow{i}I^0\to
I^1\to\cdots$, `CochainComplex.augment` forms
$$
J\xrightarrow{i\circ g}I^0\longrightarrow I^1\longrightarrow\cdots .
$$
The inclusion $f$ gives a map from $U$ concentrated in degree zero.
Exactness at $J$ follows because postcomposing $g$ with the monomorphism
$i$ preserves its kernel. Exactness at $I^0$ follows because precomposing
$i$ with the epimorphism $g$ preserves its image. Lean makes both
comparisons with `ShortComplex.exact_iff_of_epi_of_isIso_of_mono`.
The first comparison and monicity of $f$ give the isomorphism on degree
zero cohomology. The second and exactness of the old resolution in
positive degrees give vanishing in every positive degree. Thus the map
is a quasi-isomorphism, and the term in degree $n+1$ is $I^n$.

## Induction on the dimension bound

`exists_finiteProjectiveModel_bounded` keeps the bound explicit. By
`renardFiniteType_iff` and `renardNoetherian_iff`, the Noetherian category
hypothesis makes every finitely generated smooth representation a
Noetherian $\mathbb C[H]$-module.

At bound zero, $X$ is projective. Use `InjectiveResolution.self` on its
opposite. The degree zero term is the opposite of $X$. Each higher term
is zero, so its opposite embeds into $X$ by the zero map and is therefore
Noetherian and finitely generated.

At bound $d+1$, take the epimorphism $q:P\to X$ constructed above.
The direct sum $P$ is projective by its isomorphism with the categorical
coproduct of the projective summands. Each summand is finitely generated
by `smallFixedVectorGenerator_finite`, hence Noetherian.
`isNoetherian_directSum` and `isNoetherian_of_mono` give Noetherianity,
and thus finite generation, of $P$ and $L=\ker q$. Apply
`ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃_iff` to
$$
0\longrightarrow L\longrightarrow P\xrightarrow{q}X\longrightarrow 0 .
$$
It turns the strict bound $d+2$ on the projective dimension of $X$ into
the strict bound $d+1$ on that of $L$. Induction now gives a resolution
of $L^{\mathrm{op}}$ vanishing above $d$. Apply `prepend_injective` to
the opposite short exact sequence, placing $P^{\mathrm{op}}$ in degree
zero. The shifted terms retain finite generation after taking opposites
and vanish above $d+1$. Finally `finiteProjectiveModelOfDimension` uses
the given bound itself as the existential degree bound.
