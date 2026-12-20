# Ordinary Whittaker coefficient on a split classical group

`Langlands.Endoscopy.SplitBC.SplitCoefficientStatement` derives the
regular coefficient calculation used in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.4,
pp. 188–189, for the pinned Whittaker datum of split symplectic and split
odd special orthogonal groups. The normalization uses the compact
subgroup method of S. Varma, *On a result of Moeglin and Waldspurger in
residual characteristic 2*, Lemmas 3, 5–7, PDF pp. 6, 8–10 and 14.

Let \(F\) be a nonarchimedean local field of characteristic zero, \(G\)
one of the indicated groups of rank \(n\), and \(Y\) its Lie algebra
with the module topology. Fix a unitary additive character \(\psi\).
The trace pairing \(\beta\) is symmetric and nondegenerate, and
\(\dim_F Y=n+2n^2\). The statement chooses a matrix exponential chart
\(e\) around zero and an element \(X\) in the torus orbit of the sum of
the negative simple root vectors. The powers of \(X\) vanish precisely
at exponents greater than or equal to the matrix size.

Take \(G\) locally compact and totally disconnected, with two-sided Haar
measure \(\mu\), and fix additive Haar measure \(dY\) on \(Y\). Use Borel
structures on these spaces, on the stabilizer \(H\) of \(X\) and on
\(H\backslash G\), with measurable multiplication on \(H\). The statement
chooses \(a>0\), two-sided Haar measure \(dh\) on \(H\), and quotient
measure \(\nu\) compatible with \(a\mu\) and \(dh\). These choices precede
the representation family.

Let \(D\) be a finite character germ with regular dimension \(2n^2\).
Its selected term \(r_0\) must integrate over the orbit of \(X\) using
\(\nu\). The predicates on the remaining terms specify their integrals.

* `OtherRegular` requires a representative with nonzero coefficients
  in all negative simple directions, whose orbit excludes \(X\), and
  a quotient measure compatible with \(a\mu\) and a two-sided Haar
  measure on its stabilizer.
* `OtherNilpotent` requires a nilpotent representative whose orbit
  excludes \(X\), with a measure on the stabilizer quotient.

All regular terms then satisfy square homogeneity of dimension \(2n^2\).
Assume that the characters of an admissible irreducible family
\(\pi_z\) have expansion `D.AtOne` with \(a\mu,e\) and the Fourier
transform for \(\psi,\beta,dY\). Assume square homogeneity of each
lower term in its specified dimension, and at most one independent
Whittaker functional for each \(\pi_z\). Then \(D.\mathrm{coeff}(z,r_0)\)
is one if the pinned Whittaker space of \(\pi_z\) is nontrivial and zero
otherwise. Existence of the expansion and its orbital distributions
remains a hypothesis.
