# The main-term summands in chamber coordinates

`Langlands.Global.LocalWavePacketMainTermPointwise` gives the finite-dimensional
identities used to rewrite the summands of Lapid's (18) in §8 of *On Arthur's
asymptotic inner product formula of truncated Eisenstein series* (2011, p. 328).
The change of Weyl labels is the one used by Arthur in *On a family of
distributions obtained from Eisenstein series II* (1982, §1, pp. 1295–1296).

`weylParameter_add_conj_imaginary` rewrites the sum of the two spectral
parameters in (18). With Arthur's label \(t'=t\circ s\) and inputs \(iy\)
and \(iy'\), conjugation of the second input gives the sum \(i\,t(y-sy')\).
The label \(w\) with \(t'\circ w=t\) satisfies \(s=w^{-1}\).
`complexParameterPairing_eq_chamberPoint` uses the transpose of \(t\) to
evaluate the difference against the chamber point \(Y_Q\).

`bijective_chamberParamLinear_standard` uses the perfect pairing of the
standard Levi space with the annihilator of its coroots to identify the
parameter space with the dual of the Levi space. The double-dual identification gives the
transpose of each restricted simple root. `exists_simpleRootTranspose_equiv`
uses the assumed identification of the simple roots with distinct transposes
to reindex the simple roots of \(Q\) by \(\Delta_0\setminus\Delta_0^S\).
`corootPairing_prod_eq_theta` expresses their coroot pairings as \(\theta_Q\)
times the Gram volume of the simple roots and the product of the factors
\(2/\|\alpha\|^2\).

`corootCovolume_transported` computes the covolume in the coordinates
transported from the first parabolic. Its coordinate matrix consists of
pairings between Riesz representatives of the coordinate basis and a family
of vectors made up of the rescaled simple roots and the central basis.
The determinant of this square pairing matrix factors into the two Gram
volumes. Orthogonality to the center splits the second volume into the
central Gram volume and the simple-root volume with the same coroot factors
as in the denominator.

`corootCovolume_trans` uses the transpose of a change of spectral basis to
compute the change of the covolume. `corootCovolume_mul_inner_eq` cancels this
absolute determinant against the inverse factor in the induced inner
product. Finally, `mainTerm_summand_eq` cancels the shared nonzero coroot and
Gram factors in each quotient. The resulting identity uses Lean's total
division and holds on the chamber walls as well.
