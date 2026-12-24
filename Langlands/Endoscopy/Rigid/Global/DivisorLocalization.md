# Localization by a sum on an orbit

Kaletha, *Global rigid inner forms*, §3.7, Lemma 3.7.2 (p. 46), computes
localization using representatives of left cosets of a decomposition group.
Fix a position $a$ and let $H$ be its stabilizer. The local target
`LocalPlus a` is $\bar Y/I_H Y$ for the inner group $Y\subseteq\bar Y$.
`LocalTor a` takes its torsion subgroup.

For each $x$ in the orbit of $a$, choose $r(x)$ with $r(x)x=a$, taking
$r(a)=1$. Such choices amount to choosing representatives of the cosets
$H\backslash\Gamma$ via $x=\tau^{-1}a$. `term` is zero off the orbit,
and `localize_class` gives the formula
\[
 f\longmapsto\sum_{x\in\Gamma a} [r(x)f(x)]
\]
with only finitely many nonzero terms. Two choices of transporter differ
on the left by an element of $H$. Their contributions for a coefficient
in $Y$ therefore agree. Translating an inner coefficient and its position
together preserves the contribution, so even individual elementary
differences with inner coefficients map to zero. This proves descent.

If $a$ is the only possible chosen position on its orbit (`IsSeparated`),
all other coefficients on the orbit are inner. Normalization at $a$ then
gives `localize_eq`, independence on the entire numerator. `localizeTor`
uses one normalized choice and restricts the map to torsion.

Let $s$ preserve the chosen sets, commute with translation up to the kernel
of the coefficient action, and reflect membership in the orbit of $a$.
A transporter $\sigma$ toward $a$ yields a transporter toward $s(a)$
after left multiplication by a kernel element. In particular stabilizer
augmentation at $a$ is contained in that at $s(a)$, so the identity on
coefficients induces `localTransition`. Applying the transporter comparison
term by term gives `localize_shriek` for arbitrary normalized choices at
both levels. The argument requires no injectivity of $s$.
