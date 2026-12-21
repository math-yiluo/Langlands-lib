# Detection on regular source classes and preservation of cuspidality

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.9 (4)–(5), pp. 91–92, and I.4.12, pp. 97–98, use elliptic inversion
and discard points where the character is nontrivial on the full
centralizer. The definition `LocalFamily.essential` records two necessary
conditions for a nonzero regular orbital integral of a cuspidal class.
The character must be trivial on the full rational twisted centralizer,
and the point must lie outside all rational twisted conjugates of the
common regular points in the specified proper Levis. This second condition
is relative to the occurrences recorded in the family. Identification with
an intrinsic ellipticity criterion would require completeness of that list
and the corresponding geometry.

Assume the descent laws for the local diagram. By `cuspidal_iff` the
vanishing of each constant term is equivalent to vanishing of the ambient
orbital evaluations at the common regular points in that Levi. This follows
from the evaluation formula for `SourceLevi.constant` in one direction
and separation on the Levi quotient in the other. Since `OrbitCut.project`
multiplies each evaluation by an indicator, `cut_mem` proves that it
preserves the cuspidal subspace.

For `essential_of_ne` assume coherent source measures under conjugation
and conjugation invariance of the discriminant. Apply the orbital character
law to a stabilizer element and cancel the nonzero evaluation. This proves
triviality of the character there. Apply the same law to a conjugate of a
Levi point. Its evaluation is a scalar times a vanishing evaluation by
`cuspidal_iff`. Thus `detect` follows by separation on the whole source
quotient. Finally `inversion` reduces the diagram's elliptic inversion
condition to finite inverse row identities on `essential`. The existence
of those inverse coefficients remains a hypothesis.
