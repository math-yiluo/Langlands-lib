# Quotients of analytic vector bundles on smooth proper schemes

The theorem `properAnalyticLocallyFreeQuotient` proves
`ProperAnalyticLocallyFreeQuotientStatement`. Let \(X\) be a smooth proper
complex scheme. Then every finite locally free module over the holomorphic
functions on \(X(\mathbb C)\) is the target of an epimorphism from the
analytification of a finite locally free algebraic module on \(X\).

The proof goes in two steps. First,
`properAnalyticLocallyFreeQuotient_of_analyticInputs` derives the statement
from two projective inputs: algebraization of finite locally free analytic
modules, `ProjectiveAnalyticLocallyFreeAlgebraizationStatement`, and the
degree-zero direct-image comparison for coherent modules,
`ProjectiveModuleDirectImageComparisonStatement`. It also uses
`analyticLocallyFreeDescent`, which descends finite local freeness of
finitely presented modules on smooth complex schemes. Second,
`properAnalyticLocallyFreeQuotient_of_algebraization` supplies the theorem
`projectiveModuleDirectImageComparison`, and `properAnalyticLocallyFreeQuotient`
supplies the theorem `projectiveAnalyticLocallyFreeAlgebraization`.

The reduction runs as follows.

Let \(X\) be smooth and proper over \(\mathbb C\). Smoothness makes \(X\)
normal, since the base is the spectrum of a field. The algebraic theorem
`exists_projectiveModification_isIso_c` supplies a reduced \(Y\) and a
morphism \(p\colon Y\to X\). Both \(p\) and \(Y\to\operatorname{Spec}\mathbb C\)
are \(H\)-projective, and \(\mathcal O_X\to p_*\mathcal O_Y\) is invertible.
The proof views \(Y\) and \(p\) as an object and morphism over
\(\operatorname{Spec}\mathbb C\).

For a finite locally free analytic module \(M\) on \(X^{\mathrm{an}}\),
algebraize \(p^{\mathrm{an}*}M\) by a coherent module \(F\) on \(Y\).
Degree-zero comparison for \(\mathcal O_Y\) gives the analytic scalar
isomorphism. Finite local freeness then makes the adjunction unit
\(M\to p^{\mathrm{an}}_*p^{\mathrm{an}*}M\) invertible. Applying comparison
to \(F\) identifies \((p_*F)^{\mathrm{an}}\) with \(M\). Proper direct image
makes \(p_*F\) coherent and hence finitely presented. Descent of finite
local freeness makes it a finite locally free algebraic module, and the
analytic isomorphism supplies the required epimorphism.

This specializes the direct-image step in SGA 1, Exposé XII, Théorème 4.4,
proof part 2 (printed p. 250, PDF p. 266), using Théorème 4.2 (printed p. 248,
PDF p. 264). The scalar isomorphism makes the adjunction argument apply
directly to finite locally free modules.
