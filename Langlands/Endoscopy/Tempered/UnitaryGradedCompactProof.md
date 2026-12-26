# Straightening graded unitary flags

`Langlands.Endoscopy.UnitaryRegular.unitaryGradedCompact` proves
`UnitaryGradedCompactStatement` by applying `Tempered.gradedCompact` with
$\lfloor n/2\rfloor$ paired coordinate axes. The signed form is nondegenerate
by pairing with each reversed basis vector. After the paired coordinates
vanish only a possible middle coordinate remains. Its self-pairing is its
norm up to sign, so isotropy forces it to vanish too.

Writing $J$ for the signed antidiagonal, the coordinate pairing is the
conjugate of $\bar u^t Jv$. Evaluate $h^*J+Jh=0$ between eigenvectors to
see that the pairing is zero when the weights do not sum to zero.

Use the spectral valuation of the quadratic extension. Its integer ring is
the compact closed unit ball, preserved by conjugation since the spectral
norm is invariant under field automorphisms over $F$. The unitary group is
closed in the matrix units by its defining equation. Thus the integral
subgroup in it is compact. The line reduction hypothesis follows from
`QuasiSplitUnitary.exists_integral_reduction` for this valuation.

The ingredients are public in the namespace `UnitaryRegular.UnitaryFlag`:
`invol` (the conjugation of $E$ over $F$ is an involution), `coords` (the
isotropic flag coordinates of `groupOf (conjugation a) n` acting on $E^n$
through the inclusion, with the signed form `signedForm` and
$\lfloor n/2\rfloor$ paired axes), `nd` (nondegeneracy of that form),
`center` (an isotropic vector whose paired coordinates vanish is zero) and
`orthogonal` (eigenvectors of an element of the rational Lie algebra with
integer weights $i,j$, $i+j\neq0$, are orthogonal for the form).
