# Returning to elliptic coefficients on selected parts

Arthur, *A stable trace formula I. General expansions*, §7, pp. 92–95,
uses the same transfer recursion twice. Equations (7.1)–(7.2) start with
the general orbital coefficients, while (7.3)–(7.4) use the elliptic
ones. `CoefficientRangeStatement` gives a consequence for a fixed
number field and a fixed finite set of places $V$.

Let $P(C,p)$ select stable semisimple parts $p$ in systems of
`CoefficientFamilies` $C$. A selection can depend on the system.
Assume the following on every selected part.

* The two invariant input vectors coincide on the **entire part**,
  including zero coordinates.
* For every proper pair mapping into the part, if either lower input
  is nonzero, both lower inputs come from the stable restrictions of
  one auxiliary coefficient system at the given auxiliary index.
  The part of that index must itself be selected. Pairs vanishing in
  both ranges need no witness.

The proper sums, the residual coordinates on the full extended basis,
and the endoscopic coordinates then agree between the two ranges.
In particular the residual agreement also holds outside the stable
subset. This is needed for the quasi-split vanishing assertion.

One may therefore test `EllipticComparison` with a choice of range
$k(p)$ for each part. Use the orbital range only where $P(C,p)$ holds.
The admissibility conditions, the elliptic index sets, and the exclusion
of the stable subset in the second assertion all stay unchanged.

This isolates an algebraic step in the comparison of coefficients when
passing back to $V$. To apply it using (2.8) with no places added, one
still needs the invariant input identity, the compatibility of the
auxiliary data and the indicated closure of the selection. The
statement compares two ranges at $V$ and assumes no independence of
distributions on a restricted test space.
