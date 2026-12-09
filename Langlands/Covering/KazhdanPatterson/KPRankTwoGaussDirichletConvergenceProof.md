# Exponent, Hecke extension and absolute convergence of the rank-two Gauss sum series

`kpRankTwoGaussDirichletConvergence` proves `KPRankTwoGaussDirichletConvergenceStatement`, the
assertions of Kazhdan–Patterson §II.3, pp. 131–132 [1], about a `KPGaussSeriesCharacter K S n`
\(\varphi\). Such a \(\varphi\) is a continuous character of `KPGaussLocalPowerGroup K S n` that is
trivial on the diagonal image of `kpGaussModulusUnits S n`, the group \(U_n(\mathfrak A)\) of p. 131
of [1]. The construction of the Hecke extension, and through it the existence of the exponent,
use this triviality. The setting is a totally imaginary number field \(K\) containing a primitive
\(n\)-th root of unity, with every finite place outside \(S\) tame for \(n\) and the ring of
\(S\)-integers principal. The three conjuncts come from three modules.

1. **The exponent.** `KPRankTwoGaussHecke.existsUnique_hasAbsoluteExponent`
   (`KPRankTwoGaussAbsoluteExponent`) gives exactly one real \(\sigma\) with
   `φ.HasAbsoluteExponent σ`. The absolute value of the Hecke extension is a real power
   \(\|\cdot\|^{t}\) of the idele class norm, and \(\sigma=-t/n\). Uniqueness comes from evaluating
   at an archimedean place.
2. **The Hecke extension.** `KPRankTwoGaussHecke.existsUnique_isHeckeExtension`
   (`KPRankTwoGaussHeckeExtension`) gives exactly one Hecke character \(\chi\) with
   `φ.IsHeckeExtension χ`. Since the ring of \(S\)-integers is principal, every idele is a principal
   idele times an \(S\)-integral idele. Pulling \(\varphi\) back along \(n\)-th powers of the components
   at \(S\) and infinity therefore extends to a Hecke character. Two Hecke extensions agree on
   \(S\)-integral ideles by a closed-subgroup argument for the local units outside \(S\).
3. **Absolute convergence.** `KPRankTwoGaussSummability.summable_norm_kpGaussDirichletTerm`
   (`KPRankTwoGaussDirichletSummability`) proves the third conjunct. Its premises are an additive
   character \(\psi\) satisfying `IsKPRankTwoGaussAdditiveCharacter ψ S` (continuous, trivial on
   the diagonal image of \(K\), nontrivial, with conductor \(\mathcal O_v\) at every finite
   \(v\notin S\)), a nonzero \(S\)-integer \(X\), any `T : KPGaussRepresentativeFamily ψ S n X`, and
   a real \(\sigma\) with `φ.HasAbsoluteExponent σ` and \(\sigma>3/2\). Under these premises the
   norms of the terms `kpGaussDirichletTerm hζ ε ψ X φ T C` are summable over the classes \(C\).
   The restricted Gauss sum factors into local Gauss sums (`KPRankTwoGaussSumFactorization`).
   These are bounded by \(q_v^{k_v}\), and by \(\sqrt{q_v}\) at simple primes not dividing \(X\)
   (`KPRankTwoGaussSumBound`); the square-root bound uses the conductor condition on \(\psi\). The
   series is then dominated by an Euler product over the finite places that converges for
   \(\sigma>3/2\).

The proof does not use the hypothesis that \(\varepsilon\) is injective, nor that \(K\) is
totally imaginary. Uniqueness of the exponent uses only that \(K\) has an infinite place.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–132.
