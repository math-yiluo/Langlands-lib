# Levi restriction and continuous transfer

This gives a quotient form of the compatibility argument in Mœglin–Waldspurger, volume 1, I.3.1, pp. 56–57. Work with smooth ambient and Levi problems $U,V$, and the hypotheses `Data` for each, including raw existence of matches. Assume a compatible pair of parabolic charts, density of the common rows in the Levi norm rows and an `AuxTerm` for the auxiliary chart. The latter supplies the test map and the normalized comparison for aligned stable representatives.

`RowComparison.restrict` descends the continuous auxiliary test map to the stable quotients. The stable comparison with arbitrary representatives identifies evaluations on the common rows. Their image is dense in the full regular set by density of the Levi norm rows. Continuity of the normalized stable orbital integrals on this set proves preservation of the kernel, and the same argument on a difference proves `eq_of_common`.

Write $d_U,d_V$ for the two nonzero `twistDet` scalars, $T_U,T_V$ for the quotient transfers and $r'$ for stable restriction. Under `ParabolicOrbitStatement`, if $g$ realizes the indicated source constant term of $f$, `transfer_constant` proves

$$r' T_U [f] = (d_U/d_V) T_V [g].$$

Indeed, on each common row one can lift the Levi transversal so that the two matching sums agree. The transfer evaluations then differ by just this ratio. Applying the graph formula at each level cancels both determinant changes, so `preserves_matching` gives raw matching after taking the two constant terms.

Finally `commute` assumes a continuous source restriction realizing the test formula and aligned inclusion charts for the norm data. The determinant identity `LeviMatching.det_of_aligned` reduces the ratio to one. Surjectivity of the test projection gives equality of the two composites on quotients.
