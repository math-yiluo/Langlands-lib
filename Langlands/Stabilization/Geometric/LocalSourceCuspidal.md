# Cuspidality of the source orbital classes

The last part of the proof of Proposition 3.1 in James Arthur,
*A stable trace formula III. Proof of the main theorems*, §3, pp. 34 and
38–39, uses vanishing on induced arguments. Here `SourceCentre.cuspidal`
is the common kernel of regular rows on the images of a family of Levi
inclusions into \(M\). The family is a parameter. Full cuspidality
requires that it test all proper Levi constant terms.

`mem_iff_slices` identifies this kernel on an almost compact central
test with the same regular vanishing on every compact height slice. A
cut multiplies a regular row by the indicator of its height. Conversely
one can use that very height to recover the original row.

For a characteristic-zero nonarchimedean local field and the measured
constant terms of `DescentLaws`, this condition is equivalent to the
usual vanishing on slices.

* `ordinary_iff_constant` uses `SourceLevi.eval` to interpret each row
  as evaluation after taking the constant term. Separation on common
  regular points then gives zero in the invariant quotient.
* `stable_iff_constant` uses `stable_induction` for the ambient and
  lower stable sources. Detection on common regular points gives
  membership in the lower stable kernel, equivalently zero in the stable
  quotient.

`exists_cuspidal` takes the hypotheses of `SourceCentre.exists_epsilon`
and vanishing of the prescribed family on these induced rows. The latter
points can fall outside the initial common regular set for \(M\subset X\).
The proof therefore uses the full geometric pairing from interpolation,
`row_geometric` and `pairing_row` at each induced row. Restricting the
codomain of the linear map gives a cuspidal representative. The compact
correction identity, uniqueness from common regular values and
finite-support evaluation at every geometric argument in the row dual
are preserved.
