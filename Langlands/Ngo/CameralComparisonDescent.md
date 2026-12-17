# Descent of a comparison and uniqueness from a principal open

Let $G$ be a group scheme over $R$ and $F$ a functor of groups on
$R$-algebras taking injections to injections. Let $j,j'$ be natural maps
from the point functor of $G$ to $F$.

`Cameral.comparison_descent` concerns tests where a specified $d\in R$
is invertible. Assume each such test has a faithfully flat extension on
which $j$ is bijective and the two maps agree. Injectivity descends by
`AffinePointDescent.affinePointMap_injective`. For surjectivity, take a
local preimage. Any two restrictions along maps agreeing on the original
algebra have the same image by naturality. Their common target is still a
test where $d$ is invertible, so injectivity there ensures compatibility.
`AffinePointDescent.exists_affinePointMap_eq` then gives the desired point.
Preservation of injections by $F$ detects its image and also gives agreement
of the two maps before extension.

`Cameral.comparison_ext` applies when $d$ is a non-zero-divisor and $G$ is
affine with flat coordinate ring. Multiplication by $d$ remains injective
on that ring, so localization there preserves enough information to test
agreement on the universal point. Naturality gives equality on all tests.

For the fixed Weil restriction, `fixed_map_injective` uses flatness of the
toral algebra to obtain injectivity on each character via
`FixedWeil.extendUnit_injective`. `regularIso_of_bijective` passes from
bijectivity on all regular tests to the natural isomorphism condition by
checking the components after restriction of scalars.
