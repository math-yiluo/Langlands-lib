# Central shifts of stable geometric distributions

`Langlands.Endoscopy.Weighted.shiftTransport` proves
[`ShiftTransportStatement`](ShiftTransport.md). The two conclusions about
shifts have different quantifiers. The neighborhood for commutation with
transfer works for **all** distributions. The neighborhood for equisingularity
can depend on the stable geometric distribution being shifted.

## Local filters and transfer

Fix a stable class $c$. A neighborhood of $d(c)$ pulls back under $d$ to a
neighborhood of $c$. Since $p(i)=d(q(j))$ on the support of each matching
row $j$, all its terms lie over the first neighborhood when $q(j)$ lies in
the second. This gives `RowsNear` by `rowsNear_of_invariants`. Continuity of
$q$ gives an open basis for `classFilter q c`. Thus `detects_of_invariants`
applies the assumed `DenseDetectionStatement` using density of the matching
locus and continuity of the stable evaluations. This gives `Detects` at $c$.

Write $\xi=\texttt{torusMap}\ D$, and denote the actions on distributions
of $a(x)$ and $b(\xi(x))$ by $A_x$ and $B_{\xi(x)}$. Intersect the
neighborhood where the translated row identity holds with the one where
local constancy gives $\chi(x)=\chi(1)=1$. On this intersection
`TranslatedRows.dualMap` applies to the transfer $T$ and yields

$$
T^*(B_{\xi(x)}\delta)=A_x(T^*\delta)
\qquad (\delta\in\mathrm{Dist}(B)).
$$

## Moving finite support

Let $V_c$ be `geometricAt B (classFilter q c)` and put
$E=\sum_{c\,\colon\,\mathrm{Equisingular}(M,y(c))}V_c$. By definition,
`geometric B (classFilter q)` is the supremum of all $V_c$. The proof uses
`Submodule.iSup_induction` to show that each $\delta$ in this supremum
satisfies $B_{\xi(x)}\delta\in E$ for $x$ sufficiently close to one with
$\alpha(x)\ne 1$ for every $\alpha\in S$.

* For $\delta\in V_c$, apply the assumed `ShiftCentralizerStatement` with
  the supplied weight and representative comparisons at $c$. It makes
  $c_x=\sigma(\xi(x),c)$ equisingular under these conditions on $x$.
  Continuity of $\sigma(\xi(x),-)$ and compatibility with the translated
  indices give $B_{\xi(x)}\delta\in V_{c_x}$ by
  `OrbitalTranslation.onDist_local`. The class $c_x$ together with its
  equisingularity proof indexes a summand of $E$.
* Zero maps to zero for every shift. For a sum, intersect the neighborhoods
  of the two summands and use linearity and closure of $E$ under addition.

Only finite intersections occur. No common neighborhood over the whole
class space is needed.

This is the support and transfer step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), II.4.8,
p. 309, in the given orbital data. The local duals model the quotient
descriptions in I.5.1(1), pp. 119–120 and I.5.4(1), p. 129. The induction
uses only the finite-sum aspect of the stable decomposition in I.5.4(2),
pp. 129–130. The later comparison of constant terms in II.4.8 lies outside
this implication. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
