# Constant directional equations restricted to real affine lines

Suppose a polynomial in the constant directional derivative along
\(w\) kills the smooth germ of \(f\) at \(y+tw\).
`SmoothCartesianGermAffineLineStatement` asserts that the same
polynomial in the ordinary derivative of \(s \mapsto f(y+sw)\)
vanishes at \(s=t\).

Pullback along the affine line is a complex linear map of smooth
germs. The chain rule intertwines the directional derivative with
differentiation along the real parameter. This identity persists
under powers. Evaluating at \(t\) identifies those powers with
iterated ordinary derivatives, and expanding the polynomial gives
the stated equation.
