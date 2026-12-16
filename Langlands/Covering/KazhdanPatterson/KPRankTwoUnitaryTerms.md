# Truncated pairings with unitary constant terms

`UnitaryTerms fam φ` asks for a finite expansion of each standard constant
term of \(\varphi\) in generalized exponents with zero real part in the
normalized action. The numbers of summands and polynomial degrees can vary
with the parabolic and the form.

`exists_imaginaryExpansion` applies the Library's `truncatedInnerProductPolyExp`
(Lapid's formula (11)) to pairs of automorphic forms with `UnitaryTerms`.
For the given compatible compact subgroup, closed matrix realization, Haar
measure and strictly positive ray \(RY\), there is one threshold \(R_0\)
valid for all such pairs. The inner product of their two truncations
has an `ImaginaryExpansion` for \(R>R_0\).

To see this, pass from a normalized label \(x\) at a standard parabolic \(S\)
to the unnormalized label \(x+\rho_S\) using `hasExponent_iff`. Finiteness
of the standard indices and the label sets gives common bounds on the
numbers of labels and their degrees for the two forms. In the pair exponent
the two shifts by \(\rho_S\) cancel the modular correction, leaving the
pairing of \(x+\overline y\) with a real vector. Its real part vanishes.
Restrict the resulting polynomial exponential to the ray. The height threshold
in `truncatedInnerProductPolyExp` precedes the degree and label bounds, so
the same \(R_0\) can be chosen using only that threshold and the finitely
many simple root values on \(Y\).
