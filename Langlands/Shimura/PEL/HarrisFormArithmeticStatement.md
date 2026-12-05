# Arithmetic of locally standard Harris forms

`HarrisRegularFormClasses` is the positive rational similitude quotient
of regular form twists for the original Harris right adjoint. A
representative has a real isometry to the reference form and a
similitude over the full finite adeles. The center condition uses the
fixed field `E` of the CM field `F`. It asks for total positivity and a
finite-adelic identity `a = c z conjugate(z)` with `c` a rational finite
idele and `z` a unit of the actual finite-adelic center.

`HarrisFormArithmeticStatement` asks for finiteness and for the
even-degree singleton result. The hypothesis `IsScalarTower E F A`
identifies the map from the fixed field to the algebra with the map
through its CM center. The untwisted form gives the point of
that singleton. In odd degree the statement asks for central
representatives with underlying unit the specified scalar in the
original algebra. Their classes exhaust the form quotient and have
equal class exactly when their ratio is a positive rational scalar
times a global quadratic norm.

The source is R. E. Kottwitz, *Points on some Shimura varieties over
finite fields*, §7, printed pp. 393–394 (PDF pp. 21–22), and §8,
printed pp. 398–400 (PDF pp. 26–28). The even-degree Hasse principle
and odd-degree central correction there identify the two arithmetic
cases. This statement presents them in terms of actual symmetric
units of the regular module. It retains positivity at the real places
and uses all finite places as in the frames of the Harris CM problem.

For the odd-degree reduction, the reduced norm of a symmetric unit
is a scalar in `E`. Real isometry makes it totally positive. Dividing
the twist by this scalar gives a reduced norm which is a square
because the degree is odd. The finite local Hermitian criterion and
the real isometry then give the hypotheses of Landherr's theorem.
Taking reduced norms in a comparison between central representatives
gives the norm relation to the odd power determined by the degree.
An odd power detects this quadratic norm class. Conversely a central
unit with the specified norm gives the comparison.

Literature ID `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
