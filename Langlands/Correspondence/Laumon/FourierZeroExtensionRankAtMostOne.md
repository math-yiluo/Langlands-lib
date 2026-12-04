# Generic Fourier rank for slopes at most one

Fix a finite field \(k\), a prime \(\ell\) different from the characteristic of
\(k\), and a nontrivial additive character
\(\psi:k\to\overline{\mathbf Q}_{\ell}^{\times}\). Let
\(j:\mathbf G_m\hookrightarrow\mathbf A^1_k\) be the open immersion,
\(F\) a lisse \(\overline{\mathbf Q}_{\ell}\)-sheaf on \(\mathbf G_m\),
and \(K=j_!F[1]\). Assume `FourierLocalRankStatement` and that the
completed monodromy of \(F\) at infinity has slope support in
\((-\infty,1]\). Then the signed generic rank of the arithmetic Fourier
transform of \(K\) with character \(\psi\) is
\(-(\operatorname{rk} F+\operatorname{Sw}_0 F)\). If moreover \(F\) is
tame at zero, this signed generic rank is \(-\operatorname{rk} F\).
The character must be nontrivial: for the trivial character and the
constant rank-one sheaf on \(\mathbf G_m\), the geometric generic stalk
of the transform is \(R\Gamma_c(\mathbf G_{m,\bar k},\overline{\mathbf Q}_\ell)[2]\),
of signed rank \(0\), not \(-1\).

`genericRank_fourier_zeroExtendedShift_of_slopes_le_one` applies the
generic-rank formula to the perverse Weil realization of \(K\).
The pullback of its degree \(-1\) cohomology sheaf to the punctured end
is the restriction of \(F\), and the other degrees vanish there.
The rank and Swan terms for \((1,\infty)\) thus both vanish.
The signed conductor sum reduces to the contribution at zero because
the other finite stalks are lisse. If \(F\) is tame at zero,
`genericRank_fourier_zeroExtendedShift_of_tame_zero` removes the
origin Swan term and expresses the equality in \(\mathbf Z\).

`isAdicLisseSheaf_zeroExtendedShift_on_gm` gives the lissity condition
on the input complex for stationary phase. It uses the cohomology
shift isomorphism and lissity of the restriction of the cohomology of
the unshifted extension by zero.

The rank calculation is the use of Laumon (2.3.1.1)(i), printed
p. 158, in (2.5.4), printed p. 167. The source is
`laumon-1987-fourier-weil`, SHA256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
