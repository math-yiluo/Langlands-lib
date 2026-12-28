# Compact differences on a line of unramified twists

`JacquetCell.Continues.compact_integral` gives a criterion for evaluating
the nonarchimedean scalar Whittaker functional \(\Omega\) at any parameter
of its domain. AGIKMS v3 §1.8, p. 27, immediately before Theorem 1.8.1,
defines it by holomorphic continuation of the Jacquet integral with the
inverse Whittaker character. The quotient integral in §1.7, pp. 24–25,
defines the meromorphically continued Weyl operator \(J_P\). Both occur
in the local coefficient equation of §2.1.
The criterion generalizes the compact support
argument for general linear blocks in `BlockCompactJacquet`.

Take an entire line of unramified twists with flat extensions through
every parameter. Suppose the scalar Jacquet integrand of a section at
\(z\) has compact support. Choose a parabolic factor \(p(g)\) of an
Iwasawa decomposition for each coset \(gK\). Openness of \(K\) makes
this choice locally constant on the group. Along a flat extension,
the scalar integrand at \(t\) is its value at \(z\) multiplied by the
unramified character for \(s(t)-s(z)\) on the Levi projection of
\(p(\dot w_{\rm long}^{-1}n)\).

These weights vary analytically in \(t\) and take only finitely many
values as functions of \(t\) on the compact support. Integrability
at one point of the initial region therefore gives integrability
everywhere and an analytic integral, by `compactTwistIntegral`.
Analytic uniqueness identifies its value at \(z\) with the continued
functional. Compact support is required only after scalar evaluation.

For \(u\) in the Whittaker subgroup, `Parabolic.difference` is the
right translate by \(u\) minus the original section. If its scalar
integrand has compact support, `difference_integral` computes its
integral as \((\chi(u)-1)\Omega_z(f)\) by equivariance. Thus when
\(\chi(u)\ne 1\), a convergent difference determines the value even
outside the original convergence region. The compact support of that
difference is a separate geometric question.
