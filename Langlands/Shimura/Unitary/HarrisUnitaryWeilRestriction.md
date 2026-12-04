# The unitary group over the totally real field and its Weil restriction

Let `D` be a central simple unitary datum with totally real field `E`, CM field `F`, and
algebra `A`. The finite `E`-basis of `A` gives the existing unitary scheme construction with
base `E` and involution `D.involution`. Write `U` for this unitary group and `G₀` for
`D.rationalUnitaryGroupScheme`.

`rationalUnitaryWeilRestrictionIso` identifies `Res_{E/ℚ} U` with `G₀`. On a commutative
`ℚ`-algebra `S`, the two point groups are the unitary elements of
`(E ⊗[ℚ] S) ⊗[E] A` and `S ⊗[ℚ] A`, respectively. The tensor cancellation map is
`(l ⊗ s) ⊗ a ↦ s ⊗ (l • a)`. It intertwines the two scalar-extended involutions by
`E`-linearity of `D.involution`. It commutes with coefficient maps, so the induced natural
isomorphism of affine point functors gives the group-scheme isomorphism.

The general `SchemeModel.unitaryAffinePointsEquiv` uses the sections of an affine test scheme
to identify the test algebra, with naturality inherited from the multiplier-one inclusion into
the similitude group. The resulting Weil restriction is the identification between the unitary
group over the totally real field in Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.1, and its
rational model used in the Harris datum.

`unitaryAffinePointsEquiv_inclusion` identifies the multiplier-one inclusion on affine points with the inclusion of unitary elements of the coefficient algebra.
