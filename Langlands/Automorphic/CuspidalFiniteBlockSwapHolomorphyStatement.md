# Holomorphy of normalized cuspidal block swaps at finite places

`Langlands.Automorphic.CuspidalFiniteBlockSwapHolomorphyStatement` gives the
finite-place cuspidal two-block case of Mœglin–Waldspurger, Proposition I.10.
It uses a number field \(F\) with compact additive adelic quotient and two
cuspidal realizations with unitary central characters on
\(\mathrm{GL}_{r+1}\) and \(\mathrm{GL}_{t+1}\). At any finite place \(v\)
where the two presented components are irreducible and admissible, it uses
their actual `LocalRealization.padicObject` representations. The number field
and the two presentations have independent universe parameters.

On the canonical \(p\)-adic field at \(v\), fix any continuous nontrivial
unitary additive character \(\psi\) and any self-dual Haar measure \(\nu\).
The ordered blocks are `Classification.twoBlockFactors` of the two
representations, the permutation is the transposition, and the parameter is
`balancedTwoBlockParameter z`, with entries \(z/2\) and \(-z/2\).
There is a single \(\epsilon>0\) such that at every \(z\) with
\(\operatorname{Re}z>-\epsilon\), `IsNormalizedHolomorphicAt` holds and every
operator satisfying `IsNormalizedValue` is nonzero.

The two theorem premises are `NormalizedCocycleStatement` and
`TemperedHolomorphyStatement`, which express Mœglin–Waldspurger, §I.1 (1)
and (2), respectively. The cuspidal specialization uses local genericity
and unitarity to apply the unitary generic classification. In that case the
factors of the unitary classification are twists of square-integrable
representations, with real exponents strictly between \(-1/2\) and \(1/2\).
The difference of the two balanced exponents is \(z\), so the inequality in
Proposition I.10 becomes a half-plane inequality in this coordinate.

## Sources

- Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1
  (1)–(2), printed pp. 607–609, and Proposition I.10 and its proof,
  printed pp. 639–640. The generic specialization \(b_i=0\) is explicit
  at the beginning of §I.11, printed p. 640.
  `moeglin-waldspurger-1989-residual-spectrum`,
  SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
- Tadić, *Classification of unitary representations in irreducible
  representations of general linear group (non-archimedean case)* (1986),
  Theorem A(ii), printed p. 338, and Theorem D(ii), printed pp. 338–339.
  `tadic-1986-unitary`,
  SHA-256 `08e4e1e7c1ccc1e340999287867bc0448f3d8f4bab49906fbf1deda866ae4683`.
- Henniart, *Une preuve simple des conjectures de Langlands pour GL(n)
  sur un corps p-adique* (2000), Appendix A.2, printed p. 453, starts from
  local unitarity and genericity of \(\Pi_v\) and gives the strict exponent
  bound from Tadić's Theorem D and Zelevinsky's Theorem 9.7.
  `henniart-2000-simple-proof`,
  SHA-256 `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
