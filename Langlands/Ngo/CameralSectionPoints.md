# Points of the centralizer over a section

Let $G$ be an affine group scheme over a field $k$, acting by $b$ on its Lie
algebra scheme. For a $k$-algebra $R$ and an $R$-point $\varepsilon$ of that
scheme, write $J$ for `regularCentralizer b ε`. This is the stabilizer over
$R$. No regularity hypothesis on $\varepsilon$ is needed here.

For a tower $k\to R\to A$, `Cameral.jPoint` takes a point of $J(A)$ to
$G(A)$. It specializes `ambientPoint`, which composes the given morphism (here `regularCentralizerInclusion`) on points with the standard
identification $G_R(A)\simeq G(A)$ from `Lie.affineBaseChangeEquiv`.
The formula `jPoint_left` gives its underlying scheme map as the composite
with the first pullback projection. This is the map used by the conjugation
condition in `Cameral.IsComparison` for the Kostant section.

The inclusion is a closed subgroup morphism since the Lie algebra scheme is
affine over the base and hence separated. Cancellation gives `jPoint_injective`.
Associativity of composition and naturality of the base change identification
give `jPoint_map`. Finally `exists_jPoint_iff` identifies the image with the
stabilizer of the pullback of $\varepsilon$ along $R\to A$. This follows from
`ActionStabilizer.mem_range_fibreInclusion_iff` by transporting the action
through the isomorphism of the two affine tests over $k$.
