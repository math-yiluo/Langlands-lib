# Nonvanishing and independence on the additional finite places

The orbital functionals here model the integrals indexed by bounded
classes in J. Arthur, *A stable trace formula I. General expansions*,
§2, p. 31, with the orbital normalization convention of §1, (1.4).
The central torus is given as the kernel of a global central extension.
The original places contain all infinite places. At the new places the
character is trivial on bounded central elements and on central
stabilizers of conjugacy classes.

`BoundedOrbital` gives a representative $x$ on a component of the group
at the added places, a nonzero invariant measure on the left quotient
by its centralizer, and a nonzero complex scale. Absolute convergence
and the formula for the functional on finite Hecke tests are required.

`nonzero` takes a translated unit $f$ with $f(x)=1$ and the image
measure of the centralizer quotient on the ordinary class. The open set
$U$ of value one on the component has positive measure since it meets
the orbit, by `slice_nonzero` with the identity projection. It has
finite measure by integrability of $f$. Weight the image measure by $f$
and push forward to the central quotient. Its mass on the Borel set
`oneLocus` is the ordinary measure of $U$. Indeed, almost every point
is conjugate to $x$, and on this orbit `mem_oneLocus` identifies the
preimage with $U$. This proves `detect_mass`.

If the functional vanished on every finite Hecke test, cutting $f$
by the inverse image of any clopen set in the quotient would give zero
mass to that set. Clopens generate the Borel sets here, so the weighted
pushforward would vanish, contradicting `detect_mass`. This argument
allows complex character values away from $U$.

`evaluation` uses the centralizer quotient as parameter space and its
orbit map to realize `OrbitalEvaluation`. The conjugacy measure theorem
supplies the required measurable embedding and the properties of the
image measure. `independent_of_quotientMeasure` then applies the
disjoint Borel class argument to these nonzero restrictions and lifts
independence to any test space containing the finite Hecke tests.
The conclusion is linear independence for finite combinations.
