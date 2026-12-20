# Local Fourier bounds for character expansion

`Langlands.Endoscopy.Tempered.LocalHoweStatement` gives a criterion for the
local expansion at one used in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix D.4, pp. 188–189.
It derives the expansion from local invariance, concentration and finite
restriction by the finite orbit argument of `HoweGerm`. The criterion
leaves the two analytic bounds explicit.

Let \(F\) be a nonarchimedean local field and \(Y\) a finite-dimensional
\(F\)-space with its module topology and Borel measurable space. Let \(T\)
be the Fourier transform for a nontrivial unitary additive character, a
nondegenerate symmetric bilinear form and an additive Haar measure. The
group \(G\) is Hausdorff, locally compact, sigma compact, totally disconnected
and nonarchimedean, with a two-sided Haar measure \(\mu\) on the Borel
sets. Its continuous action on \(Y\) preserves the form and measure and
commutes with scalars. Let \(e\) be an open partial homeomorphism from
\(Y\) to \(G\) defined at zero with \(e(gy)=g e(y)g^{-1}\) whenever both
arguments are in the source. In the application \(e\) is a chart at the
identity.

Take a family of admissible representations \(\pi_i\) and character germ
data \(D\) with finitely many regular and lower terms. Assume `D.FiniteCone G N`,
so \(N\) is closed and covered by finitely many orbits with invariant
distributions among the terms of \(D\), each supported on the orbit closure
with support containing the orbit. Assume square homogeneity of every term
of \(D\) with its given dimension.

Fix nonzero \(t_n\in F\) tending to zero. For each \(i\) and every
distribution \(Q\) on \(Y\) which gives
\(\Theta_{\pi_i}(b)=Q(T\varphi)\) on all test pairs `InChart e φ b`,
put \(R_n(f)=Q(y\mapsto f(t_n^2y))\). Require that `LatticeInvariance G R`
imply `LocalHoweBounds N R` for these dilates.

* `LatticeInvariance` means that \(R_n(f\circ g)=R_n(f)\) eventually,
  uniformly for \(g\) in any given compact set and \(f\) invariant under
  translations by any given compact open additive subgroup.
* `LocalHoweBounds` requires eventual vanishing of \(R_n(f)\) for each
  test \(f\) zero on \(N\). It also requires one compact open additive
  subgroup \(L\) for which the restrictions of the \(R_n\) to
  \(L\)-invariant tests eventually lie in one finite-dimensional space.
  The level and the threshold may depend on the sequence.

Then there are coefficient families \(c,c'\) such that
`(D.withCoefficients c c').AtOne μ π e T`. For each \(i\), a single
neighborhood of zero works for **all** chart tests supported there, with
\[
\Theta_{\pi_i}(b)=\sum_a c_{ia}D_{\rm reg,a}(T\varphi)
                 +\sum_j c'_{ij}D_{\rm lower,j}(T\varphi).
\]
