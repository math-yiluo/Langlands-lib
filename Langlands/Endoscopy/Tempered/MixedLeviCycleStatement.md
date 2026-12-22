# Fixed Levi classes and grouped general linear factors

`Langlands.Endoscopy.Tempered.MixedLeviCycleStatement` is a derived step in
the comparison of inducing extensions in AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, §1.7 p. 24, §1.10 pp. 29–30
and Appendix D.2 pp. 181–182. The single-block calculation in Lemma 6.3.1
on pp. 106–107 motivates the reduction. The statement treats a product
presentation with signed cycles already grouped into factors.

Let \(s\) be the Levi automorphism, acting by \(\theta_j\) in the product
coordinates \(\alpha\). Suppose \(\pi\) corresponds to the external product
of irreducibles \(\rho_j\), and \(\pi\circ s^{-1}\simeq\pi\). Each factor
admits a forward extension \(\rho_j\simeq\rho_j\circ\theta_j\). Indeed,
fixedness gives an equivalence of external products, and restricting to a
single group detects its irreducible class. This part requires no choice of
Whittaker functional, even on a residual factor.

For a chosen \(j\), suppose a topological group chart \(\beta\) identifies
the action with a rotation of \(m+1\) general linear groups of width \(n\),
with the cycle twist at the last output. Assume the chart representation is
the external product of admissible irreducibles \(\tau_k\) with specified
nonzero functionals spanning their lines for a common character preserved by
the twist. The width belongs to a proper Levi, and ECR1 is assumed for
smaller tempered keys. Then \(n\) is strictly below the ambient degree and
the chart representation is equivalent to the repeated product of \(\tau_0\).
This is the representation equivalence used by `HasCycleBlock`.

With the product measure in this chart, a character-compatible lift of the
cycle subgroup, `IsBlockCharacterSource` on the first slot, and the stated
pullback of the cycle matching relation, the result gives `IsGLCycle` on
the original factor. Its extension and trace data come from the single-block
identity. The assertion does not construct the charts, supply matching
orbital integrals, or identify the scalar of an arbitrary extension of the
whole Levi.
