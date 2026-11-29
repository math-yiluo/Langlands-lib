# Open immersions through which every rational point factors

Module `Langlands.AlgebraicGeometry.OpenImmersionRationalPoints`,
namespace `Langlands.AlgebraicGeometry.ClosedRationalPoints`.
All declarations are at an arbitrary universe `u`.

## Setting

`k` is an algebraically closed field, `X`, `Y` are schemes over `Spec k` (objects of
`Over (Spec k)`), `Y` locally of finite type, and `j : X ⟶ Y` a morphism over `Spec k` whose
underlying morphism of schemes is an open immersion. A rational point of `Y` is a section
`Spec k ⟶ Y` over `Spec k`.

## Statements

- `surjective_of_isOpenImmersion_of_forall_rationalPoint`: if every rational point of `Y`
  factors through `j`, then `j` is surjective on underlying points.
- `connectedSpace_of_isOpenImmersion_of_forall_rationalPoint`: if moreover `X` is connected,
  then `Y` is connected.

## Implemented proof

The complement of the open range of `j` is closed. If it were nonempty, it would contain a
closed point (`nonempty_inter_closedPoints`, as `Y` is a Jacobson space by
`LocallyOfFiniteType.jacobsonSpace`), and over an algebraically closed field every closed
point is the image of a rational point (`exists_rationalPoint_of_isClosed`, module
`ClosedRationalPoints`). That rational point factors through `j`, so its image lies in the
range, a contradiction. Connectedness follows because `Y` is the continuous image of the
connected space `X` (`Function.Surjective.connectedSpace`).
