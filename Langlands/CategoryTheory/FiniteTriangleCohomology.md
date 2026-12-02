# Finiteness in the cohomology sequence of a triangle

In an exact sequence of modules `X₁ ⟶ X₂ ⟶ X₃`, the theorem `finite_X₂_of_exact`
proves that `X₂` is finite as a set if `X₁` and `X₃` are finite. The kernel of the
second map is the image of the first map, so it is finite by a surjection from `X₁`.
The range of the second map is a subset of `X₃`. Finiteness of the kernel and range
gives finiteness of `X₂` by `AddMonoidHom.finite_iff_finite_ker_range`.

The module applies this argument to the long cohomology sequence of a distinguished
triangle `T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁[1]`. It uses
`DerivedCategory.HomologySequence.exact₃` on the sequence
`Hⁿ(T₂) ⟶ Hⁿ(T₃) ⟶ Hⁿ⁺¹(T₁)` and
`DerivedCategory.HomologySequence.exact₁` on
`Hⁿ(T₃) ⟶ Hⁿ⁺¹(T₁) ⟶ Hⁿ⁺¹(T₂)`. The results are
`finite_homology_obj₃_of_distTriang` and `finite_homology_obj₁_of_distTriang`,
respectively.

The two `finite_homology_rightDerivedFunctor` lemmas apply the same results to the
image of a distinguished triangle under the right derived functor of an additive
functor to modules. The source is abelian and has K-injective resolutions. The
image is distinguished by `Functor.IsTriangulated` for the right derived functor
in weil-conjectures.
