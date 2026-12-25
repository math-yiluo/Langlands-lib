# Proof of the expansion from local Fourier bounds

`Langlands.Endoscopy.Tempered.localHowe` proves
[`LocalHoweStatement`](LocalHoweStatement.md): if, for each character
\(\Theta_{\pi_i}\), every Fourier extension \(Q\) whose dilates
\(R_n(f)=Q(y\mapsto f(t_n^2y))\) satisfy `LatticeInvariance` also satisfies
`LocalHoweBounds`, then each character has one neighborhood of zero on which
\[
\Theta_{\pi_i}(b)=\sum_a c_{ia}D_{\rm reg,a}(T\varphi)
                 +\sum_j c'_{ij}D_{\rm lower,j}(T\varphi)
\]
for all chart tests `InChart e φ b` supported there. The proof uses only the
eventual invariance and the two bounds; it does not use Howe finiteness.

## Declarations

The file proves `localHowe` and two lemmas in the namespace
`Langlands.Endoscopy.Tempered.LocalHowe`. The lemmas assume of the sequence
\(R_n\) only eventual invariance: for each group element \(g\) and test
\(f\), eventually \(R_n(f\circ g)=R_n(f)\).

* `LocalHowe.vanishes`: if moreover \(R_n\) eventually kills every test
  vanishing on the finite cone \(N\) of the germ data \(D\), then \(R_n\)
  eventually kills every test killed by all the regular and lower orbital
  distributions of \(D\).
* `LocalHowe.coefficients`: under `LocalHoweBounds N R` there are a compact
  open additive subgroup \(L\) and an index \(n\) such that \(R_n\) agrees on
  all \(L\)-invariant tests with a linear combination of the regular and lower
  orbital distributions of \(D\).

## The proof of `LocalHowe.vanishes`

Let \(V\) be the subspace of tests eventually killed by the \(R_n\). Let
\(E\) be a linear form vanishing on \(V\). For each \(g\) and \(\varphi\),
eventual invariance puts \(\varphi\circ g-\varphi\) in \(V\), so \(E\) is
invariant. A test vanishing on the cone lies in \(V\) by the concentration
hypothesis, so \(E\) kills it. Apply `HoweGerm.vanishes`, which needs
invariance at every index, to the constant sequence with value \(E\). It
shows that \(E\) kills every test \(f\) in the common kernel of the regular
and lower terms. Since this holds for every \(E\) in the algebraic
annihilator of \(V\), the test \(f\) lies in \(V\)
(`Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff`).

## The proof of `LocalHowe.coefficients`

`LocalHoweBounds` gives the concentration on \(N\), a compact open additive
subgroup \(L\) and a finite-dimensional space \(W\) of linear forms on the
\(L\)-invariant tests that eventually contains the restrictions of the
\(R_n\). Discard the finitely many indices before this happens, so that all
restrictions of the shifted sequence lie in \(W\). On the \(L\)-invariant
tests, `LocalHowe.vanishes` makes the shifted sequence eventually kill the
common kernel of the restricted regular and lower terms. Then
`HoweGerm.extractCoefficients` gives one index at which the restriction of
\(R_n\) is a linear combination of these terms.

## The proof of `localHowe`

The proof first derives from the finite dimensionality of \(Y\) over the
local field the Hausdorff, locally compact, second countable, totally
disconnected and topological group structures that the lemmas need.

Fix \(i\). Since \(\mu\) is left and right invariant, the character
\(\Theta_{\pi_i}\) is conjugation invariant
(`Character.distribution_isConjugationInvariant`). Then `chartFourier`
supplies a distribution \(Q\) with \(\Theta_{\pi_i}(b)=Q(T\varphi)\) for all
chart tests. Applied to the sequence \(t_n^2\), which tends to zero, it also
gives eventual invariance at each fixed element and test, and the uniform
statement `LatticeInvariance`. The hypothesis of the statement turns
`LatticeInvariance` into `LocalHoweBounds`, and `LocalHowe.coefficients`
gives \(L\), \(n\) and coefficients \(a,c\) with
\[
R_n(f)=\sum_a a_a D_{\rm reg,a}(f)+\sum_j c_j D_{\rm lower,j}(f)
\qquad (f\ L\text{-invariant}).
\]

Put \(s=t_n^2\) and let \(U=L^\perp\) be the annihilator of \(L\) for the
self-dual bicharacter of the pairing. Since \(L\) is compact, \(U\) is open,
and compact open duality (`compactOpenDoubleAnnihilator`) gives
\(U^\perp=L\). The neighborhood of zero for \(\Theta_{\pi_i}\) is
\(sU=\{x: s^{-1}x\in U\}\). For \(\varphi\) supported in \(sU\),
`HoweGerm.onLattice` shows that the dilate \(y\mapsto T\varphi(s^{-1}y)\) is
\(L\)-invariant. Applying \(R_n\) to this dilate gives \(Q(T\varphi)\),
hence \(\Theta_{\pi_i}(b)\). Applying a regular or lower term of dimension
\(d\) to it gives, by `SquareHomogeneous`, its value at \(T\varphi\) times
`dilationRadius (t n) ^ d`. The coefficients
\(a_a\,\mathtt{dilationRadius}(t_n)^{\dim}\) and
\(c_j\,\mathtt{dilationRadius}(t_n)^{d_j}\) therefore give the expansion on
\(sU\). Choosing these coefficients and this neighborhood for each \(i\)
proves `(D.withCoefficients c c').AtOne μ π e T`.
