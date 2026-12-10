# The polynomial recurrence from the rotation orbital integrals

Consider compact germ expansions on Iwahori tests in ranks \(brs\)
and \(r's'\), at slopes \(d/b\) and \(0/1\). Their coefficients are
indexed by partitions of \(s\) and \(s'\), respectively. The
corresponding trace pairings use rotations of exponent \(drs\) in
the upper group and exponent zero in the lower group. Assume the
upper signed trace formula with sign \((-1)^{(brs-s)d}\) and the
lower trace formula with sign one.

Let \(f'\) be a positive integer with \(s=f's'\). Suppose the
upper rotation orbital integrals vanish on shapes with a block
size indivisible by \(f'\). For each divisible shape suppose the
orbital integral equals the lower one on the shape with block
sizes divided by \(f'\) in order. Then the signed upper germ
polynomial is the lower germ polynomial with \(X_i\) replaced
by \(X_i^{f'}\).

`cyclicRotationSlopeTest` permits applying each supplied expansion
to its rotation test and removing the slope cutoff. The signed
trace formulas identify the resulting orbital values with the
respective partition pairings. `howeGermIncidenceRecurrence` turns
the resulting shape relations into the Adams substitution.

This is the passage from the compact expansions and the orbital
recurrence to the polynomial identity in Waldspurger VII.2. The
analytic inputs in the source are III.4, V.11 and VI.4.
[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
