# Projected real correction coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.1, pp. 564–565, and V.6.2, p. 567, use the coefficients
at \(\exp(H_L)\) in the recursion (4). `ProjectedCorrectionStatement`
explains why the projected root formula gives entries of the logarithmic
algebra. It works on the Euclidean root realization of `GMFamily`.

Let \(K\le L\le a\) be the split spaces of a chain of Levis, starting
with the Levi for \(a\). Let \(R_K\) be the roots in `R` vanishing on
\(K\), as in `rootsAt`. For a nonzero restricted root \(\alpha\) on
\(L\), `pullRoot` is the form \(H\mapsto\alpha(H_L)\) on \(a\).
The statement places it in `projectedForms` and gives positivity of
`realRootBase` on the regular set. For any nonzero real scale \(t_\alpha\)
this base is
\[
 b_\alpha(H)=\left|\exp(t_\alpha\alpha(H_L))-
                  \exp(-t_\alpha\alpha(H_L))\right|_{\mathbb R}.
\]

For \(\rho(\alpha)=q_\alpha\alpha\), `projectedCorrection` uses
`leviCorrection` and `correctionFamily` of `Langlands.Stabilization.Local.Weighted`.
The chamber factor at \(i\Lambda\) for a positive restricted root is
\(\exp(i\Lambda(\rho(\alpha))\log b_\alpha/2)\), with the spectral
half of II.1.5, pp. 194–196. The chamber sum divided termwise by the
corresponding \(\theta\) is evaluated at zero by the regular limit of
II.1.2, pp. 186–187.

Write \(T\) for the distinct nonzero restrictions of \(R_K\) to \(L\),
including both signs, and \(n=\dim L-\dim K\). `projectedRootSum` is
\[
 \sum_{B\subseteq T,\ |B|=n}
  \sqrt{\det(\langle\alpha,\beta\rangle)_{\alpha,\beta\in B}}
  \prod_{\alpha\in B}\frac{q_\alpha\log b_\alpha(H)}2.
\]
The factors of two use the convention of `Weighted.Expansions.RootExpansionStatement`
for II.3.2, pp. 281–282. Each independent set of unsigned directions
has \(2^n\) signed choices. The finite expression belongs to `logFunctions`
and equals one for \(K=L\). The equality of the chamber limit with this
expression takes the common weighted theory's `RootExpansionStatement`
as an explicit premise. The logarithmic membership and the diagonal
normalization of the finite sum hold independently of that premise.
