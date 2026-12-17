# First Chern class in the bounded constructible category

Let $\ell$ be prime and $X$ a separated scheme of finite type over a field
$k$ of positive characteristic different from $\ell$.
`Langlands.Geometry.firstChern` assigns to a Picard class $L$ a morphism

$$
c_1(L):\mathbf 1_X \longrightarrow \overline{\mathbf Q}_{\ell,X}(1)[2]
$$

in `Langlands.Geometry.Perverse.Db`. The target is
`boundedConstructibleTateTwist ℓ X 1 2` in the conventions of
`WeilConjectures.SmoothPurity.TateTwistBoundedConstructible`.

The construction uses `DerivedChern.chern`, the pro-étale Kummer boundary
with rational coefficients evaluated on the generator of the free module.
Since $\ell$ is nonzero in $k$, its image in the ring of global functions
on $X$ is a unit. The lemma `firstChern_exact` therefore supplies the
short exact sequence by `ProEtaleKummer.shortExact`. The derived morphism
lifts to the full subcategory because both the unit and the shifted twist
are bounded constructible. The class itself also makes sense without
separatedness or the positive characteristic restriction when the field
characteristic differs from $\ell$.

`FirstChernStatement` asserts additivity for tensor products and pullback
compatibility for any morphism $g:Y\to X$ of such separated finite type
$k$-schemes. The naturality square uses the inverse of the strong monoidal
unit map on the source and `boundedConstructibleUpperStarTateTwistIso` on
the target. In particular the class keeps its Tate twist under pullback.

This is an auxiliary construction for the hyperplane class used in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), p. 122, proof of Proposition 7.5.1. The statement concerns the
class and its functoriality. Hard Lefschetz requires further arguments.
