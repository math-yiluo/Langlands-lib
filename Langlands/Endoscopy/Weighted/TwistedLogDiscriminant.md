# The discriminant of the twisted point and of its logarithm

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146, compares the two factors in the orbital integrals (2) and
(4). The unit contributions and equal valuations on p. 145 give equality
of the absolute discriminants before taking square roots. This reads the
half power on the Lie side of the intermediate display on p. 145 in
light of the calculation and of (2) and (4).

`TwistedLogDiscriminantStatement` makes this comparison over a
characteristic-zero nonarchimedean local field under `WaldspurgerGroupBound`
for a connected reductive group $G$. Fix a realization of the twisted
space, a twisted Jordan decomposition $\delta=g\xi$ and algebraic
automorphisms $\alpha,\beta$ acting on rational points by twisted
conjugation by $\xi,\delta$ respectively. Let $k:D\to G$ present the
connected fixed group of $\alpha$ with $D$ connected reductive. Suppose
$Y$ is a topologically nilpotent Lie element of $D$ whose exponential
maps to $g$.

For $\tau=d\beta$ the fixed space is $dk(\ker(\operatorname{ad}Y))$.
The residue-normalized absolute value of the twisted discriminant of
$\tau$ equals that of the Lie discriminant of $Y$, and the corresponding
square-root factors agree. These conclusions need no regularity
assumption. The factors and conjugation actions of the twisted space in
`JordanLogarithmStatement` supply the linear hypotheses of
`JordanDiscriminantStatement`.
