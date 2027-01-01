# From matched regular integrals to a unique quotient isomorphism

`nonstandardOrbital` proves
[`NonstandardOrbitalStatement`](NonstandardOrbital.md), the quotient argument
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6 (4), p. 698, and the corresponding criterion on linear forms.
Fix the local triple and both ambient Haar measures. The hypothesis `Data`
supplies measured rows for corresponding regular pairs, coverage of both
regular stable loci and convergence on each orbit. The proof keeps the
analytic existence of matching tests in both directions explicit as `BothWays`.

Write $R$ for the common type of measured rows and $q_i$ for the two quotient
maps. On each stable quotient $Q_i$, the linear map
$E_i : Q_i \to (R \to \mathbb C)$ collects the orbital evaluations.
The [separation theorem `orbitalQuotient`](../../Endoscopy/SimultaneousTransferQuotient.md)
makes each $E_i$ injective. On a test class each coordinate evaluates the
finite sum of normalized orbital forms. Expanding the forms gives the sums
in `Matches`, so `Data.matches_iff` yields

$$
f \text{ and } g \text{ match} \quad\Longleftrightarrow\quad
E_1(q_1 f) = E_2(q_2 g).
$$

In `Data.exists_unique`, every class has a test representative, so each
direction of `BothWays` gives one inclusion between the ranges of $E_1$
and $E_2$. Composing the isomorphism onto the first range with the
identification of ranges and the inverse of the second range isomorphism
gives $e : Q_1 \simeq Q_2$ with $E_2(e x)=E_1(x)$. Injectivity of $E_2$
then gives $e(q_1 f)=q_2 g$ exactly when $f,g$ match. This determines $e$
on every class. Conversely, `Data.Identifies.bothWays` represents the classes
$e(q_1 f)$ and $e^{-1}(q_2 g)$ by tests to obtain matches in both directions.

For such an $e$, `Data.Identifies.dual_iff` says that $d'\circ e=d$ on
$Q_1$ exactly when $d(q_1 f)=d'(q_2 g)$ on every matching pair. The forward
implication substitutes the graph equality. For the converse, represent
any $x\in Q_1$ by $f$ and choose a match $g$. Then
$d'(e x)=d'(q_2 g)=d(q_1 f)=d(x)$. This argument concerns the algebraic
duals. The restriction to nilpotent support in (5) is a separate question.
