# Real powers in the Artin multisegment label

The two shifts in the mixed GL calculation of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Corollary 4.5.3
and §7.6, use the determinant absolute value. To compute them on the
parameter side we use the following derived compatibility for arbitrary
real exponents.

For a real number $s$, `artinPower F E s` is the complex unit character
$w\mapsto \nu_A(w)^s$ on the Weil subgroup for $E$, where $\nu_A$ is the
positive Artin norm. For any positive-rank L-representation $\phi$ and
supercuspidal correspondence $c_0$ satisfying `IsSupercuspidalCorrespondence`,
`artinLabel_twist` proves

$$
  \operatorname{artinLabel}_{c_0}(\nu_A^s\phi)
    = \operatorname{artinLabel}_{c_0}(\phi).\operatorname{twist}(s).
$$

`BlockLabel.twist` first handles the geometric correspondence. The
normalized spectral character at a real exponent is the real absolute
value power, so its pullback by determinant gives exactly the twist on
cuspidal data. `AssemblyTwist.isBlockSum_twist` transports a decomposition
with the same block lengths. `AssemblyTwist.multisegmentOf_twist` computes
the resulting multisegment using supercuspidal twist compatibility.

On passing to standalone Weil coordinates, `localWDClass_twist` identifies
the twist of the full pair. The dual in `artinWD` inverts this character
by `GLNormalization.dualClass_twistClass`. Under geometric reciprocity
the inverse of the Artin norm is the normalized absolute value on the
reciprocity image, by `standaloneWeilEquiv_normCharacter`,
`geometricNorm_spec` and `localNormCharacter_eq_normalizedAbs`. The two
inversions thus yield the exponent $s$ on the GL side. `BlockLabel.unique`
identifies the resulting label with the chosen one.
