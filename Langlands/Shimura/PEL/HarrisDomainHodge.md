# The right complex structure on the Harris conjugacy domain

`harrisDomainMatrix` evaluates the actual conjugated real group homomorphism
at \(i\). It is continuous in the homogeneous quotient topology. The
centralizer of this value is the Harris stabilizer, so the value determines
the quotient point. The proof uses the signature matrix at the distinguished
real place.

`domainKottwitzI` transports the negative of that value to the original real
scalar extension of the CM algebra. This sign gives the fixed Kottwitz
complex structure in the reference chart. On a representative \(g\) it
acts on the right by \(gJ_0g^{-1}\), using the real matrix splitting to
interpret \(g\). The formula respects the original rational action.
The bilinear similitude identity proves positivity for a positive-multiplier
representative, since evaluation after right multiplication by \(g\)
multiplies the form by \(\nu(g)\).

The conjugacy description is from M. Harris and R. Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties* (2001),
§III.1, printed pp. 91–92 (PDF pp. 99–100). The positive Hodge convention is
the one used in R. E. Kottwitz, *Points on some Shimura varieties over
finite fields* (1992), §§4 and 8. The Library's `HarrisHodgeInput` supplies
the alternating form and the fixed complex action.
