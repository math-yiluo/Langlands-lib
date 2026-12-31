# Aligning torus actions for semistandard descent

Let $G$ be a connected reductive group over a field $F$, let $i:T\to G$ be
a maximal split torus, and let $θ$ be an $F$-automorphism of $G$.
A `BasedApartmentAction` consists of a point $g\in G(F)$, the automorphism
$σ$ of $T$ through which $\operatorname{Int}(g)θ$ acts on the torus, and
a $σ$-fixed cocharacter nonzero on every relative root.
`ApartmentAlignmentStatement` asserts existence and says that the torus
automorphisms of any two such choices are intertwined by an automorphism of
$T$ induced by a rational normalizer point.

This internal result combines the fixed generic cocharacter construction
in `Langlands.GroupScheme.Rational.FixedGenericCocharacter` with the trivial
stabilizer of a chamber in the relative Weyl group. In semistandard descent
one can choose a based action separately inside each inducing Levi. The
intertwining relation permits a common parametrization of their ambient
fixed apartments. It makes no assertion that the chosen cocharacters or
rational correcting points are themselves conjugate.
