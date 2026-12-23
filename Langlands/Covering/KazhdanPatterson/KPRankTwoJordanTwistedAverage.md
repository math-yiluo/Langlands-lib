# A twisted norm-one boundary average

This is the character-weighted variant of `jordanNormOneAverage`. Let $I$ denote the norm-one idèles and let $\chi$ be a continuous unitary idèle character trivial on principal idèles and nontrivial on $I$. With covolume one for the principal subgroup, `tendsto_jordanTwistedAverage` proves
\[
 |t|\int_I \chi(u)\, f(tu)\,d\nu(u)\longrightarrow 0
 \quad\text{as }|t|\longrightarrow 0
\]
for every continuous compactly supported adèlic test with values in a complex Banach space. The statement takes an additive Haar measure with rational covolume one for the underlying theta limit.

First integrate the character on a fundamental domain for the principal subgroup of $I$. A translate is again a fundamental domain. Invariance under principal idèles makes the integral independent of this translation, while translation by $u$ multiplies it by $\chi(u)$. A nontrivial value forces the integral to vanish.

The twisted test on $I$ is integrable by unitarity and properness of the norm-one parametrization at fixed $t$. Unfolding over the principal subgroup writes the average as the integral of $\chi(u)|t|\,\texttt{jordanTheta}(f,tu)$ on a fundamental domain. Absolute integrability of the translates follows by unfolding the norm. Subtract the additive integral of $f$ inside the character weight, using the vanishing character integral. Since $|tu|=|t|$, the adèlic theta limit bounds the resulting integrand uniformly over the fundamental domain. Integrating this bound over a set of measure one gives the limit.
