# Descent of a prescribed isomorphism from induced objects

`Langlands.CategoryTheory.AdjunctionLift.CounitDescentStatement` is a
lifting criterion using a presentation in the source category. Write
composition right to left. Let $i:B\to A$ have a faithful right adjoint
$r$, with counit $\varepsilon$, and suppose every epimorphism of $A$ is
regular. Fix functors $F,E:A\to Z$ preserving coequalizers and a natural
isomorphism $\gamma:Fi\simeq Ei$. There are no assumptions on $Z$ beyond
being a category.

The following conditions are equivalent.

1. For every $Y,W$ in $B$ and **every** $f:iY\to iW$ in $A$, one has
   $\gamma_W F(f)=E(f)\gamma_Y$. This is `NaturalOnImage`.
2. The same identity holds for the maps $\varepsilon_{iW}:iriW\to iW$.
3. There is a unique natural isomorphism $\beta:F\simeq E$ with
   $\beta i=\gamma$.

In particular, when $i$ is induction on a support stratum and $Z$ is a
larger category, this criterion allows the extensions to take values in
that larger category. It requires an actual comparison on the full image
of induction. Naturality of $\gamma$ as a map of functors on $B$ alone
only tests morphisms $i(g)$.

## Origin

This formulation isolates a sufficient hypothesis in the lifting argument
of Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, `cheng-kaletha-2607-10660-v1`,
`Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
§2.6 pp. 12–14 and proof of Proposition 3.8.3 pp. 42–44. It is an
independent categorical deduction. The presentation is the coequalizer
of $ir(\varepsilon_X)$ and $\varepsilon_{irX}$ with quotient
$\varepsilon_X$, as in Mathlib's `LiftLeftAdjoint.counitCoequalizes`.
The test in (2) arises because every $f$ in (1) factors as $i$ of its
adjunct followed by $\varepsilon_{iW}$.
