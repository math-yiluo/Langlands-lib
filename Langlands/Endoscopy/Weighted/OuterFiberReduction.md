# Outer descent for a moving orbital integral, given the two descent steps

Module `Langlands.Endoscopy.Weighted.OuterFiberReduction`, namespace
`Langlands.Endoscopy.Weighted.Unramified`.

The theorem `outerFiber_of_parabolicFiber_of_outerQuotient` proves the
implication

$$
\texttt{ParabolicFiberStatement} \wedge \texttt{OuterQuotientStatement}
\Longrightarrow \texttt{OuterFiberStatement}.
$$

These are the statements of the modules `ParabolicFiber`, `OuterQuotient`
and `OuterFiber`: the parabolic descent of a moving orbit, the finite
outer sum over compact open cosets, and the outer descent of Arthur,
*The local behaviour of weighted orbital integrals*, §6, pp. 250–252, for
the moving orbital integrals of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–196. The implication
holds between fixed universe instances: for `OuterFiberStatement.{t,m,e,u,v,d,y,w,z}`
it uses `OuterQuotientStatement.{u,d}`, with the universes `u` of `G` and
`d` of `D`, and `ParabolicFiberStatement.{t,m,e,d,y,w,z}`, with the
universe `d` of `D` and the universe `y` of the twisted spaces in
`parabolicTerms`. The module also proves two auxiliary results.

## Generic equality

`genericEq_iff_eventually` restates `GenericEq S f g`, equality for all
points near one off the root walls, as eventual equality of `f` and `g`
in the filter `𝓝[positions F S] 1`. It is
`eventually_nhdsWithin_iff`. All eventual statements below are taken in
this filter, so they can be intersected with `filter_upwards`.

## Finite combinations of parabolic terms

`span_parabolicTerms` assumes `ParabolicFiberStatement`. Let $\delta$ be
a function on the torus and $f$ an element of the complex span of
`parabolicTerms S A ν δ`. Then $f(b)$ is eventually integrable for $\nu$,
and

$$
b\longmapsto \delta(b)\int f(b)\,d\nu
$$

agrees generically with an element of the complex span of
`correctedTerms F I S`. The proof is by induction on the span
(`Submodule.span_induction`).

- For a generator $f=Q_b$, the integrand of a moving orbit $Q$ with
  `MovingOrbit.Parabolic` data for $\nu$, the definition of
  `parabolicTerms` gives eventually $Q.\delta(b)=\delta(b)$ and
  integrability of $Q_b$. `ParabolicFiberStatement` applied to $Q$ and
  $\nu$ gives an element $g$ of the span with $Q.\mathrm{integral}\,\nu$
  generically equal to $g$. Since $Q.\mathrm{integral}\,\nu(b)
  =Q.\delta(b)\int Q_b\,d\nu$, replacing $Q.\delta(b)$ by $\delta(b)$
  gives the claim.
- For $0$ take $g=0$.
- For a sum $f_1+f_2$, integrability is additive. On the set where both
  are integrable, `integral_add` and distributivity give the sum
  $g_1+g_2$ of the two corrected combinations.
- For a multiple $c\,f$, integrability is preserved and
  `integral_const_mul` gives $c\,g$.

## The outer descent

Let $P$ be a moving orbit with `MovingOrbit.Outer` data: a compact open
subgroup $K$ and a compact set $T\subset H\backslash G$, and for $b$ near
one in general position the integrand $P_b$ is strongly measurable,
supported over $T$ and right $K$ invariant; for every $g$ with $Hg\in T$
the fiber `outerFiber j (P.integrand b) g` agrees eventually with $f_g(b)$
for some $f_g$ in the span of `parabolicTerms S A L.ν P.δ`.

1. `OuterQuotientStatement` for `O`, $K$ and $T$ gives a finite set
   $T_0\subset G$ with $Hg\in T$ for $g\in T_0$, together with its
   integrability criterion and integral formula, valid for every
   identification `N : OuterMeasures O j R L` and every integrand of the
   above type.
2. For each $g\in T_0$, `span_parabolicTerms` applied to $f_g$ and the
   eventual equality of the fiber with $f_g(b)$ give $\varphi_g$ in the
   span of `correctedTerms` such that eventually the fiber at $g$ is
   integrable and
   $$
   P.\delta(b)\int_{A\backslash D} (P_b)_g\,d\nu_L=\varphi_g(b).
   $$
   These choices are made at once for all $g$ (`choose!`).
3. Since $T_0$ is finite, these eventual statements and the eventual
   regularity of $P_b$ hold simultaneously (`eventually_all_finset`).
   For such $b$ the criterion of step 1 gives integrability of $P_b$ for
   $\nu_R$, which is the first assertion of `OuterFiberStatement`, and the
   integral formula gives
   $$
   P.\mathrm{integral}\,\nu_R(b)
   =P.\delta(b)\sum_{g\in T_0}\Bigl(\int_{A\backslash D}(P_b)_g\,d\nu_L\Bigr)
     \nu_O(HgK)
   =\sum_{g\in T_0}\nu_O(HgK)\,\varphi_g(b).
   $$
4. The function $\sum_{g\in T_0}\nu_O(HgK)\,\varphi_g$ lies in the span
   of `correctedTerms`, and step 3 is the asserted generic equality.

The theorems use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
