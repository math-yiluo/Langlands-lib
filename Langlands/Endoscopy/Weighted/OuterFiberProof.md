# Outer descent for a moving orbital integral: the proof

Module `Langlands.Endoscopy.Weighted.OuterFiberProof`, namespace
`Langlands.Endoscopy.Weighted.Unramified`.

The theorem `outerFiberStatement` proves
[`OuterFiberStatement`](OuterFiber.md), the outer descent of Arthur, *The
local behaviour of weighted orbital integrals*, §6, pp. 250–252, for the
moving orbital integrals of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–196. It is the
implication `outerFiber_of_parabolicFiber_of_outerQuotient` of the module
[`OuterFiberReduction`](OuterFiberReduction.md), applied to two proofs:

- `parabolicFiber` in `Langlands.Endoscopy.Weighted.ParabolicFiberProof`,
  which proves [`ParabolicFiberStatement`](ParabolicFiber.md), the descent of
  a moving orbit with parabolic data to an element of the complex span of
  `correctedTerms`;
- `outerQuotient` in `Langlands.Endoscopy.Weighted.OuterQuotientProof`, which
  proves [`OuterQuotientStatement`](OuterQuotient.md), the finite outer sum
  over compact open cosets $HgK$.

Both theorems are universe polymorphic. For
`OuterFiberStatement.{t,m,e,u,v,d,y,w,z}` the reduction uses
`ParabolicFiberStatement.{t,m,e,d,y,w,z}`, at the universe `d` of the group
`D` and the universe `y` of the twisted spaces in `parabolicTerms`, and
`OuterQuotientStatement.{u,d}`, at the universes of `G` and `D`.

## The route

The page of `OuterFiberReduction` gives the argument in full. In short:

1. `OuterQuotientStatement`, for the compact open level $K$ and the compact
   set $T\subset H\backslash G$ of `MovingOrbit.Outer`, gives finitely many
   representatives $g\in T_0$ with $Hg\in T$. These are chosen before the
   integrand, so one finite set serves for every $b$.
2. For each $g\in T_0$ the fiber of $P_b$ at $g$ agrees eventually with an
   element $f_g(b)$ of the complex span of `parabolicTerms`. Induction on
   that span, with `ParabolicFiberStatement` for each generator, shows that
   $f_g(b)$ is eventually integrable and that
   $P.\delta(b)\int f_g(b)\,d\nu_L$ agrees generically with some
   $\varphi_g$ in the span of `correctedTerms`. The external scalar of each
   generator agrees eventually with $P.\delta$, which is what lets the same
   scalar multiply every term.
3. For $b$ near one in general position, all these finitely many eventual
   statements hold together with the regularity of $P_b$. The criterion of
   `OuterQuotientStatement` gives integrability of $P_b$ for $\nu_R$, and its
   integral formula gives
   $$
   P.\mathrm{integral}\,\nu_R(b)=\sum_{g\in T_0}\nu_O(HgK)\,\varphi_g(b),
   $$
   an element of the span of `correctedTerms` evaluated at $b$.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
