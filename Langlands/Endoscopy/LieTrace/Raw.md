# The fourth term of the ordinary Lie transfer factor

`rawOrbital` is the integral over the left quotient by the centralizer of a regular Lie element with exactly the measure used in `LieKernel.Kernel.J`. `rawFactor` multiplies the factor in `OrdinaryData` by
\[
  |D^G(x)|^{1/2}/|D^H(y)|^{1/2}.
\]
This restores the fourth term omitted in Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1, p. 154. The convention of §1.3, p. 155, uses the normalized integrals instead.

`RawMatchingStatement` gives the resulting equality for arbitrary transversals at one row of `OrdinaryMatches`. It assumes regularity of their points and equality of the target discriminant factors with the nonzero factor at the row. An empty source transversal gives a zero sum. The assertion concerns equality of the integrals as numbers. Absolute convergence is a separate predicate `Converges`.
