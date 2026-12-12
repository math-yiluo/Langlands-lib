# Translation of constant-coefficient operators on smooth germs

`SmoothCartesianGerm.recenter x` pulls a smooth germ at \(x\) back to
the germ at the origin along the translation \(y\mapsto x+y\).
Pullback preserves the complex algebra operations, and evaluation at the
origin after pullback equals evaluation at \(x\) before pullback.

The Fréchet derivative of the translated representative at \(y\) is the
original derivative at \(x+y\). This gives commutation with real directional
derivatives. Tensor product induction extends the commutation to complexified
directions. Induction in the symmetric algebra then proves
`recenter_symmetricDifferential` for all constant-coefficient operators.
