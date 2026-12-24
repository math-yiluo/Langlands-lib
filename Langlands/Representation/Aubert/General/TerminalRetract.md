# Terminal quotients of direct summands

`StandardComplex.cutDiagram` displays the normalized standard complex as a
diagram on sets of removed roots. Three elementary consequences of the
complex and the category decomposition allow one to detect support sizes.

* If the Jacquet modules indexed by `J` with `J.card < I.card` vanish,
  the degrees above `Complex.terminalDegree I` vanish. In each coordinate
  the complementary index has size less than `I.card`, so the induced
  space of functions has zero coefficient space.
* Suppose `Y` is a retract of `X`, the complex of `X` has homology
  concentrated at `m`, and the degree `d + 1` of `Y` vanishes for some
  `d ≠ m`. Each degree `d` vector of `Y` maps to a cycle of `X` by
  naturality. This cycle is a boundary. Projecting back shows the original
  vector is a boundary, so the terminal quotient of `Y` in degree `d` is
  zero. This also covers `d = 0`.
* For a category decomposition, the central projector of a vanishing
  component of `X` acts by zero on each subrepresentation and then on
  every quotient of that subrepresentation, by naturality. A subquotient
  belonging to this component has the same projector acting as the
  identity and must vanish.
