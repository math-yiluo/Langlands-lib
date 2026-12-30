# Tempered factors for the first maximal isotropic completion

Choose the split even orthogonal form in dimension \(2m+2\) and the
flag with dimensions `c.finish`, whose final space is the first
maximal isotropic half. `specialWingPair` and `fullWingPair` denote
the opposing parabolic pairs in the special and full groups. For both
of them and both fields \(\mathbb R\) and \(\mathbb C\), the four
existence theorems start with an irreducible unitary representation
of the actual Levi, tempered for a Haar measure on the zero group.
Assuming the general linear correspondence in
`TemperedGLParameterStatement`, they produce a single completed
tensor factorization into irreducible unitary tempered blocks and
bounded Weil parameters for those blocks. These conclusions use
`IsRealProductParameter` and `IsComplexProductParameter`.

Here `fullWingPair` uses the completed flag itself. When `c.last = m`,
the convention `ClassicalTits.Even.fullLevel` retains an extension for
the stable flag. The completed flag chart only describes the subgroup
preserving the chosen half. The corresponding reflection on the group
with a residual plane is treated in `ArchimedeanFullLevi`.

The group isomorphisms are `specialWingEquiv` and `fullWingEquiv`
from `ArchimedeanWingLevi`. To check the compact subgroup hypothesis
of `ArchimedeanGLProduct`, express a compact element in its product
coordinates. The Levi maximal compact is induced from the ambient
maximal compact. Its matrix satisfies \(g^*g=1\), so
`leviHom_star_mul_self` in `ArchimedeanLeviTempered` gives
\(a_i^*a_i=1\) in every general linear block. Over the reals this
is the transpose condition and over the complex numbers it is the
conjugate transpose condition. `generalLinearStructure` identifies
these conditions with membership in the required maximal compacts.
The product theorems then apply with no residual factor.
