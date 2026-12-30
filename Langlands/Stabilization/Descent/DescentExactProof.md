# Exactness at the three-factor quotient

`descentExact` proves [DescentExactStatement](DescentExact.md). Under its
representative and lifting hypotheses there is a unique pair of homomorphisms
$$
U \xrightarrow{q_\infty} Q_\infty \xrightarrow{q_0} Q
$$
with the prescribed formulas. The second map is continuous and
$\operatorname{im} q_\infty = \ker q_0$. This is the exactness used for
character descent in C. Mœglin and J.-L. Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.6–7.7, pp. 881–894 and VII.7.9,
p. 899 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## The two maps

Write $p$ for `R.project`. The change and product hypotheses allow
[descentInfinity](DescentInfinityProof.md) to descend the projected triples
of representatives to a unique homomorphism satisfying
$q_\infty(\mathrm{cls}(r)) = p(\mathrm{triple}(r))$.

The private lemma `assembleExactDescent` uses this result for general
abelian factors. In `LocalFormulas`, each pair of paths starts from the
same local data. [descentArrows](DescentArrowsProof.md) identifies their
values after reduction to $Q$. Consequently the product homomorphism kills
the three signed relations. [descentProjection](DescentProjectionProof.md)
gives the unique continuous homomorphism satisfying
$$
q_0(p(x)) = a(x_1)b(x_2)c(x_3).
$$
The two individual uniqueness results give uniqueness of the pair by
`Prod.ext`.

## The two inclusions

For $u\in U$, surjectivity of `C.cls` gives a representative $r$. For this
$r$, `LocalFormulas` supplies three adelic lifts $d_1,d_2,d_3$ of the factor
values and a global class $g$. [descentBoundary](DescentBoundaryProof.md)
uses the four component formulas to identify $d_1d_2d_3$ with
$\mathrm{diag}(g)$. The same reduction used for the pairwise comparisons
kills this diagonal class, so $q_0(q_\infty(u))=1$.

For the reverse inclusion, [descentReverse](DescentReverseProof.md)
requires lifts for each triple $x$ with $p(x)\in\ker q_0$. The displayed
product formula gives $a(x_1)b(x_2)c(x_3)=1$, exactly the premise of the
lifting hypothesis. The resulting representative uses the same compact
lifts $k_v$ that give $x_{3,v}=\kappa_v(k_v)$. The cochain, centre and
localization hypotheses allow `descentReverse` to compare the first two
coordinates as well. This gives $\ker q_0\subseteq\operatorname{im} q_\infty$.
The arithmetic construction of the lifts remains an input.

## Image and openness

Applying the second part of `descentProjection` to the formula for $q_0$
gives $\operatorname{im} q_0 = \operatorname{im} a \vee \operatorname{im} b
\vee \operatorname{im} c$, the subgroup `imageGroup a b c`. It also gives
an open mapping criterion. If this subgroup is open in $Q$, the product
of the three factors is $\sigma$-compact, and $Q$ is Hausdorff and Baire,
then $q_0$ is open. Verifying these hypotheses for the geometric groups
is separate from this implication.
