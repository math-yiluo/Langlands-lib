# Degree-zero direct-image comparison for projective complex morphisms

Let `f : X ⟶ Y` be a morphism between reduced `ℂ`-schemes locally of finite type.
Assume `f.left` is H-projective, so it admits a closed immersion into a relative
projective space over `Y`. For a coherent algebraic module `F` on `X`,
`ProjectiveModuleDirectImageComparisonStatement` asserts that
`(complexModuleDirectImageComparison f).app F` is an isomorphism. Its source is
the analytification of the algebraic direct image of `F`. Its target is the
direct image of the analytification of `F` along the map of complex points.

The source is SGA 1, Exposé XII, Théorème 4.2, part 1, in degree zero
(printed p. 248, PDF p. 264). The comparison in equation (4.1.1) comes from
the scalar analytification square and the analytification unit. In Lean this
is the component of the natural transformation constructed in
`ComplexModuleMorphisms`. The reduced hypotheses match the scalar sheaves
of holomorphic functions on complex points used by that construction. SGA 1
formulates comparison for all proper morphisms and all nonnegative degrees
using complex analytic spaces.
