# The centralizer of a Lie section

For an affine group scheme $G$ over a field $k$, a relative Lie scheme $V$
and a rational tangent vector $x$, `LieSection.fibre_range_eq` computes the
image of the inclusion of the stabilizer fibre at `lieSectionEquiv V x`.
After identifying the base change of $G$ along the identity with $G$, the
image as a subgroup functor is `Lie.elementCentralizer G x.toMul`.

The fibre condition on a test scheme is an equation fixing the pullback of
the section. The proof first removes the identity base change from this
equation. On an affine test the pullback is the vector chart evaluated at
the extension of $x$. Equivariance of the relative chart identifies the
fixed point equation there with the centralizer condition on affine points.
For a general test, the forward implication follows by restriction to each
affine test mapping to it. For the reverse implication, equality of the
two morphisms can be checked on an affine open cover.

The fibre inclusion is a closed immersion since the relative Lie scheme is
separated. Thus it represents the centralizer. `LieSection.fibreIso`
identifies any other representative with this fibre by uniqueness of
representatives of the subgroup functor. This supplies the group scheme
isomorphism used in the section description of the ordinary orbital sum.
