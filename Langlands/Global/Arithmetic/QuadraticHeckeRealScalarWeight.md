# Real scalar weights of imaginary quadratic Hecke characters

`exists_complexCharacter_of_realScalarWeight` determines the algebraic form of
a continuous character of the complex units whose restriction to the real units
is a nonnegative integral power. The restriction to the unit circle is an
integer power. Evaluation at minus one gives the parity relation between the
two exponents. The sum and difference equations then give integral
holomorphic and antiholomorphic exponents. Polar decomposition verifies the
formula on all complex units.

`isAlgebraic_of_quadratic_realScalarWeight` applies this result at the unique
complex place of an imaginary quadratic field. It puts the two exponents at
the chosen embedding and its complex conjugate in `InfinityType`.
