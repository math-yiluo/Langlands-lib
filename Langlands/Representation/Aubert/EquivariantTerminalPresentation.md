# Equivariant presentations of the terminal objects

`CutComplex.Diagram.EquivariantPresentation` equips a terminal presentation
with compatibility of the quotient projection with the group action. The
degree carries the finite product of the individual actions. In `gen_action`,
placing a vector in one coordinate commutes with this action since every
other component stays zero. Applying the projection proves equivariance of
each generator map, including the zero maps outside the chosen degree.

The two constructions in `Langlands.Aubert` instantiate this description
directly from the definitions of the respective terminal objects.

* `ActualCutComplex.terminalPresentation` uses the degree itself at zero,
  with identity projection. In positive degree `FiniteExactEuler.terminal`
  is the cokernel of the preceding matrix differential. The projection is
  the quotient map by its linear range with the induced action.
* `General.Complex.terminalPresentation` uses the projection in
  `General.Terminal`. Its kernel is the boundary, which agrees with the
  incoming image by cases on the degree. The boundary is zero at degree zero,
  where this construction still takes the quotient.
