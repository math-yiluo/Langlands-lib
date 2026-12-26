# Proof of full-Levi approximation on real test quotients

`realFullApproximation` proves `RealFullApproximationStatement`, the
full-Levi case of the weak formulas in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.6.2,
pp. 565–566, V.6.3, p. 568 and V.6.4, p. 569, in dual Haar coordinates.

In `full_law`, let $d$ be a distribution in the coefficient space $D$.
Evaluation of $1\otimes d$ is exactly $d$. The scalar estimate gives
$d(\pi(T_H f))\sim_w d(\pi f)$. The lemma `compare_constant` adds or
subtracts the error in this estimate. This changes the expansion for a
lift $z$ into weak equivalence of its translated evaluations with those
of $1\otimes d$. Detection on translated tests identifies this with
$[z]=[1\otimes d]$.

For a subspace $D_0$ with inclusion $i:D_0\to D$, compose $i$ with
tensoring by $1$ and the quotient map to obtain $\xi$. The constant
lift witnesses existence for each input. The preceding equivalence
forces any competing map to agree pointwise, giving uniqueness by
linearity and extensionality. If all restricted roots vanish, the
inverse of the evaluation isomorphism in `germDetermination` sends
$d$ to $[1\otimes d]$. Hence evaluation composed with $\xi$ is $i$.

`space_law` takes a translation-stable test space and obtains both the
scalar estimate and detection from `germTranslation`, the proof of
`GermTranslationStatement`. It uses the continuous functional
$d\circ\pi$ for the estimate and the continuous surjection $\pi$ for
detection; the translation is $T_H f = $ `translateTest` $(b(H))\,f$.
For a `KOrbital.Component` the test space is `source` on the real
points with the identity projection, and its translation stability is
the first conjunct of `germTranslation`. For a `RealStable` it is the
auxiliary test space `ArchIntegrals.aux`, that is `ArchTest.auxiliary`
for the continuous projection `Y.E.project`, the central inclusion
`Y.E.includeCenter` and the character `Y.S.χ`, and its translation
stability is the auxiliary conjunct of `germTranslation`. In both cases
centrality of $b(H)$ identifies right translation with the required
pullback $f(x)\mapsto f(b(H)x)$, and the uniqueness and evaluation
argument uses `germDetermination`, the proof of
`GermDeterminationStatement`.
