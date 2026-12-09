# Basis of the integral away Tate twist

The scalar normalization in Lan, *Arithmetic Compactifications of PEL-Type Shimura
Varieties* (2008), Proposition 1.4.3.3, uses the integral roots-of-unity Tate twist
at an algebraically closed geometric point as a free module of rank one over
the away profinite integers.

`awayIntegralBasis` assembles the prime-adic bases of the roots-of-unity
inverse limits by the prime-product comparison. Each retained prime is
assumed invertible in the field. `geometricAwayIntegralBasis` carries the
basis to the ring of functions on the geometric point. With the coupled
integral and rational scalar comparisons, `awayAdeleBasisOf` extends a basis
to the rational away Tate twist. Its value on the integral comparison of a
profinite scalar is the rationalization of the corresponding integral value.
