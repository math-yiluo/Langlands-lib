# The diagonal of the bundle stack on a proper smooth curve

`Langlands.Ngo.Hitchin.bunSchemeDiagonal` proves
`BunSchemeDiagonalStatement`. Let $X$ be a proper smooth curve over $k$,
let $G$ be a smooth affine group scheme over $X$, and let $x,y$ be two
bundles over a parameter scheme $T$ over $k$. The isomorphism presheaf on
schemes over $T$ is represented by a scheme locally of finite presentation
over $T$.

## From bundle isomorphisms to sections

The modules `BunDiagonal.TorsorFamily` and `BunDiagonal.TorsorModel` use
the scheme of equivariant maps between the two torsors on $T\times_k X$.
Equivariant maps of torsors are invertible. The scheme $Y$ of such maps is
affine over the product by descent after pulling back to the first torsor,
and locally of finite presentation by the fppf property of the twist.
Comparing equivariant families with arrows between pullbacks, including their
restriction maps, gives `diagonal_as_sections`. This is a natural isomorphism
of the presheaf of sections of $Y$ with the diagonal fiber in the statement.

## Finite coordinates for sections

First suppose $T$ is affine with ring $R$. Choose a finite cover of $X$ by
irreducible affine opens $U_i$ with rings $A_i$. The preimage of $U_i$ in
$Y$ has a ring $B_i$ finitely presented over $R\otimes_k A_i$. A section over
an affine test with ring $C$ gives compatible ring maps
$B_i\to C\otimes_k A_i$ above the parameter map.

The key finiteness argument in `CurveCover`, `BoundedFunctions` and
`UniformBound` applies to each $b\in B_i$. Pulling back $b$ and applying any
$k$-linear functional on $C$ gives a function on $U_i$. On each chart meeting
$U_i$, clearing a denominator for $b$ on a principal open bounds the poles of
all these functions simultaneously. Their possible numerators modulo the
chosen denominators form finite dimensional spaces by the dimension bound
on the curve. The kernel of the map recording these residues extends to
global functions, which form a finite dimensional space by properness.
The extension uses zero on charts disjoint from $U_i$. In particular no
connectedness hypothesis is necessary.

`TensorEquations`, `ChartEquations`, `UniversalCharts` and `Overlap` turn
these bounds into a finitely presented $R$-algebra. Use variables for the
coefficients of the images of finitely many generators of each $B_i$ in the
finite dimensional spaces just obtained. Impose the relations and agreement
on the pairwise intersections by vanishing of tensor coefficients. Each
tensor equation needs only finitely many scalar equations. The restriction
maps on points are determined by pushout squares of rings.

`ProductChart`, `ReadSections` and `GlueSections` identify the tensors with
functions on the actual product charts, verify the restriction squares by
affine base change, and glue agreeing points to a section using the open
immersions of the affine charts. `Parameters` and `UniversalSection` realize
the parameter algebra as a spectrum $I$ over $T$ and construct its universal
section. Every section over an affine test satisfies the bounds and thus
comes from a map to $I$. Two maps yielding the same section agree by the
uniqueness of specialization on the universal tuple.

## Passing to all schemes

In `affine_base` the universal section induces a morphism from the
representable presheaf of $I$ to the section presheaf by Yoneda. Both are
fppf sheaves. The bijection on affine tests therefore gives an isomorphism
on the full slice by `Picard.LineHom.isIso_of_bijective_affine`.

For general $T$, `local_base` identifies restriction to an affine open with
the section presheaf on the corresponding product by `sectionBaseChangeIso`.
The pulled back coefficient scheme remains affine and locally of finite
presentation. `sections_representable` applies
`LocalRepresentation.exists_affine_representation` to glue the local
representatives and descend their two properties. Composing the resulting
presheaf isomorphism with `diagonal_as_sections` gives the required
representative and the local finite presentation of its structure map.
