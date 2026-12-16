# Constant finite group schemes and their left actions

For a scheme `S : Scheme.{u}` and a finite group `G : Type v`, `group S G`
is the group object in `Over S` with underlying scheme the coproduct of
copies of `S` indexed by `G`. Finiteness gives countability and hence
`Small.{u} G`, so the summands retain their original labels even when the
universes differ. There are no conditions on the base.

## Components and group law

`sectionHom S g` is the coproduct injection. Its composite with the structure
map is the identity, and `sectionsColimit` is the coproduct universal property
in schemes. On a test scheme `Y` over `S`, `point Y g` is the structure map
followed by this section. The morphism `component Y g` pairs that point with
the identity of `Y`. The squares comparing these inclusions with the original
sections are pullbacks by cancellation of the product pullback square.
Finite coproducts of schemes are van Kampen, so `componentsColimit` exhibits
the product with `Y` as a coproduct of copies of `Y` on underlying schemes.
In particular this argument works over disconnected tests. It does not
require a general point of the constant scheme to have one global label.

`extend` glues a family of morphisms in the slice on those copies. The rule
`lift_point_extend` evaluates the result on a constant label and an arbitrary
test point. Multiplication uses left translation of the labels on the second
factor. `extend_unit` and `extend_assoc` check the corresponding diagrams for
any family satisfying the left action laws. For associativity the proof
reassociates the product and restricts twice, once for each group label.
Applying these results to the left translations and checking the other unit
and inverse diagrams on sections gives `groupObject`. The formulas
`point_one`, `point_mul` and `point_inv` express the resulting group operations.

`group_etale` follows from Zariski locality on the source. The same method
gives local quasi-finiteness. The finite coproduct of the identity maps is
proper by `FiniteCoproduct.isProper_sigmaDesc`, hence finite by
`IsFinite.of_isProper_of_locallyQuasiFinite`, yielding `group_finite`.

## The graph criterion

`Action G f` specifies endomorphisms `a g` of the actual scheme `X` commuting
with `f : X ⟶ S`. The identity acts trivially and `a (g * h) = a h ≫ a g`.
For finite `G`, `A.modObj` uses `extend` on these endomorphisms in the slice,
with the same unit and associativity argument. `A.component_smul` recovers
the original `a g` on each copy of `X` and `A.point_smul` gives the test-point
formula.

`A.GraphCoproduct` says that the maps `(a g, id)` exhibit `X ×ₛ X` as a
coproduct in schemes. By `A.component_leftSMul` they are exactly the
restrictions of the shear `(m,x) ↦ (m • x,x)`. Its underlying map is thus
the canonical isomorphism comparing two coproduct cocones. The forgetful
functor from the slice reflects isomorphisms, giving `A.isIso_leftSMul`.
This part uses no covering hypothesis on `f`.

This is an internal derivation from the group scheme and Cartesian action
interfaces, universality of finite scheme coproducts and the morphism
properties above. It supplies the action and shear calculation for the
fppf torsor criterion independently of any particular root datum or quotient.
