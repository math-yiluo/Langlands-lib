# Realization of a descent cocycle outside the bad places

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed pp. 838–839 (parameter map and $p_2$), pp. 840–841
(comparison), pp. 841–843 (2)–(4) and p. 844 (return to the given class).

`DescentRealizationStatement` combines `DescentSectionStatement`,
`DescentInertiaStatement` and `DescentChartStatement` as explicit premises.
Fix a triplet and a diagram with quotient maps $q,p$ as in `DescentChart`.
The input is a cycle $(q\circ t,p(s))$. Its first entry need only lift at
the level of cohomology. More precisely `HasLift` asks for a crossed lift $u$
continuous in the matrix realization and some $b$ such that

$$q(u(w))=q(t(w))b^{-1}w_S(b).$$

`obstruction` uses the sign of (2), namely
$j(t(w)\theta(t(w))^{-1}s\,\sigma_w(s)^{-1})$. Its local classes must agree
with those of the triplet cocycle. This is the $p_2$ condition after projection
modulo the locally trivial kernel. At inertia outside $V$ the inputs are the
pointwise comparisons of `InertiaLift` for the original $t,s$. We also need
closedness of the dual group, semisimplicity of $j(s)\widehat\theta$ and the
self-centralizing property of the connected fixed torus in the neutral
centralizer, recorded by `MaximalFixed`.

The conclusion gives the central cocycle law and an actual global datum
unramified outside $V$ with a presentation using the original $t,s$. Among
presented data in the same diagram, its torus equivalence class consists
precisely of those with cohomologous parameter. The inputs leave open the
lifting and fixed-point theorems on the covering groups. Realization of the
stable pair, the $p_1$ root comparison, ellipticity and relevance are further
steps in the image assertion for $J(H)$.
