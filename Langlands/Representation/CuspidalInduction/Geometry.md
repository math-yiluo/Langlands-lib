# Geometry

Fixed geometric input for iteration. An earlier depth is retained
as a cut when we move to a new one. All systems are on the same set of
points, even when successive subdivisions have different carriers.

## Declarations

- [`Strata.face`](Geometry.lean#L17)
- [`Grid`](Geometry.lean#L21) — A subdivision, possibly with auxiliary cuts, and its apartments along positive-dimensional cells.
- [`Geometry`](Geometry.lean#L32)
- [`cp`](Geometry.lean#L61)
- [`InvertibleLevels`](Geometry.lean#L64)
- [`groupAt`](Geometry.lean#L67)
- [`antitone`](Geometry.lean#L70)
- [`openStab`](Geometry.lean#L76)
- [`conjugates`](Geometry.lean#L80)
- [`encounters`](Geometry.lean#L90)
- [`depth_min`](Geometry.lean#L94)
- [`nested`](Geometry.lean#L104)

## Direct inputs in this proof

[Assembly](Assembly.md), [Positive Drop](PositiveDrop.md)

## Used in

[Lift Along](LiftAlong.md), [Stage](Stage.md)

[Lean source](Geometry.lean) · [Compact induction theorem](../CuspidalInduction.md)
