# Shifting minimal-Levi points into the constant-term threshold region

`RationalConstantTermChamberShiftStatement` concerns a standard cocharacter
\(\zeta\) of a face \(J\) and a field unit \(\tau\) with \(\tau^n\to0\).
For every nonnegative threshold \(t\) and every cocharacter \(y\) dominant for
\(J\), the minimal-Levi uniformizer point of \(y\) enters the full threshold
region after multiplication by \(\zeta(\tau)^n\). All further nonnegative
powers preserve the threshold. For a closed matrix representation, the
offset \(n\) is bounded by a fixed multiple of one plus the matrix height
of the uniformizer point. The multiple is uniform in \(y\).

`minimalLeviCocharacterPoint` uses the actual minimal Levi. Its image in the
ambient group is the dynamic cocharacter point. The valuation comparison
`rationalMinimalH0_minimalLeviCocharacterPoint` follows by evaluating each
restricted rational character. Evaluation of a character on a cocharacter
value raises \(\tau\) to the lattice pairing, so the resulting \(H_0\) is
\(\operatorname{ord}(\tau)\otimes\zeta\).

`rationalConstantTermChamberShift` uses `exists_abs_latticePairing_le` to
bound each root evaluation on the uniformizer point by a constant times one
plus its height. The shift leaves the pairings in \(J\) unchanged and
increases every other simple-root pairing by a positive constant per step.
The proof takes the ceiling of a common upper bound for the required offsets
obtained by summing the quotients for the finitely many outside roots.
This calculation uses the height and chamber conventions of Waldspurger I.1
and the contracting translations in the proof of VI.2.3. [Waldspurger,
printed pp. 239–240 and 299–301](https://doi.org/10.1017/S1474748003000082).
