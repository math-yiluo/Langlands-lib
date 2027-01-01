# Matching for one auxiliary datum

`Langlands.Endoscopy.Transfer.MatchingStatement` relates the raw integrals in [Orbital](Orbital.md) to the normalized rows of [SimultaneousTransfer.MatchingRows](../SimultaneousTransfer/MatchingRows.md). The statement concerns a nonarchimedean local field $F$ of characteristic zero. It compares two formulations of the existence assertion. Neither side of that equivalence is assumed to hold for arbitrary factor data.

## Groups, measures and rows

Use a rational chart with twist $\alpha$ on $G$, a chart with twist $\theta$ on $H$, and its lift $\varphi$ on the auxiliary extension $J=H_1$ with induced central kernel $C$. The ordinary case takes the trivial automorphisms and trivial source character. The inputs are `Source` $D$, `Stable` $S$ for `Auxiliary` $E$, and `NormData` $N$. The tests are a Schwartz–Bruhat function $f$ on $G(F)$ and a locally constant function $g$ on $J(F)$ transforming by $\chi^{-1}$ under $C(F)$ with support compact modulo that kernel in the sense of `E.testSpace S.χ`.

Write $\delta$ for a regular point upstairs and $\bar\delta$ for its projection. `N.rows E` requires strong ambient regularity of $\bar\delta$ in the geometric norm chart. This condition can hold even if no rational source point matches. `N.Representatives E δ` contains one regular $p$ from each rational twisted conjugacy class related to $\bar\delta$ in that chart. `StableRepresentatives` does the same for the geometric class of $\delta$ upstairs.

`MatchesWith N D S Δ f g` requires `N.CompatibleMeasures D S`. This includes source and target coherence and `NormData.LocalTransfer` for each related pair. In a common diagram for the pair the restriction of the torus map $\xi$ gives a continuous open homomorphism from the source neutral centralizer on rational points to the downstairs target neutral centralizer on rational points. The kernel is finite. On an open neighborhood of the identity where the homomorphism is injective, the pushforward of the restricted source Haar measure is the target Haar measure restricted to the image. The target integral acts on $J(F)$ by lifts from $H(F)$. This is the local measure comparison of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, pp. 34–35, using the diagram of I.1.10, pp. 13–14. The passage from neutral to full source quotient uses counting measure on the rational components as in [Orbital](Orbital.md).

For every row the predicate requires existence of a source transversal and the following equality for **every** source transversal $R$ and stable transversal $T$,

$$
 SO_{\delta,T}(g)=\sum_{p\in R}\Delta(\delta,p)\,O_p^{\alpha,\omega}(f).
$$

The right hand side is `transferSum` with the full source stabilizer. When the matching locus is empty, the empty sum forces vanishing of the stable integral. The form of the equation follows Kottwitz–Shelstad, *Foundations of twisted endoscopy* (1999), §5.5, pp. 70–71, (5.5.1). `MatchesWith` allows the raw coefficient to be specified separately. It does not impose the factor laws on an arbitrary function $\Delta$.

## Conversion of the normalized equation

For the specialization `Matches A f g`, the input `A : Factors N D S` provides a nonzero factor on related pairs, a bifactor ratio and the character law on the extension by zero. Denote that extension by $\Delta_1$. Write $D_G(p)$ and $D_H(\bar\delta)$ for the **square roots** of the absolute moving determinants, as in `sqrtDiscriminant`. Their quotient is `deltaIV`. The sign change between $1-\operatorname{Ad}(p)\alpha$ and $\operatorname{Ad}(p)\alpha-1$ disappears under the absolute value.

The source quotient matters in the twisted case. Put $\sigma=\operatorname{Int}(p)\alpha$ and let $I^\circ$ be the connected fixed group. For strongly regular $p$, Kottwitz–Shelstad §3.3, p. 28, uses the maximal torus $T_p=\operatorname{Cent}(I^\circ,G)$. Their §4.5, p. 46, takes the source determinant on $\mathfrak g/\operatorname{Lie}(T_p)$. Here `sqrtDiscriminant` takes it on $\mathfrak g/\ker(1-d\sigma)$. Thus moving directions in $\operatorname{Lie}(T_p)$ contribute here. In the ordinary regular case the two quotient spaces agree. In general, identifying the extra toral determinant with a scalar from pinned data requires a separate comparison.

Let $b=N.\mathrm{twistRoot}=d(\theta^*)^{1/2}$, the square root of the absolute moving determinant on the pinned source torus. Then `rawFactor A` is

$$
 \Delta(\delta,p)=b\,\Delta_1(\delta,p)\frac{D_G(p)}{D_H(\bar\delta)}.
$$

In particular the explicit multiplier $b$ in this row formula is additional to the full moving determinant quotient `deltaIV`. The formula keeps the local Haar comparison fixed. It makes no identification of that comparison with a different choice of invariant volume forms or of $\Delta_1$ with a particular absolute normalization in another convention.

In the notation of Mœglin–Waldspurger I.2.4, the normalized source row is

$$
 b\sum_p\Delta_1(\delta,p)[I_p(F):I_p^\circ(F)]^{-1}D_G(p)O_p^\circ(f),
$$

where $O_p^\circ$ uses the neutral quotient. The normalized target sums $D_H(\bar q)O_q(g)$ over the stable transversal. `MatchingStatement` asserts that a family of finite source transversals exists and that the projected discriminant is constant on each geometric class upstairs. Given convergence, it identifies the normalized target and source rows respectively with $D_H(\bar\delta)$ times the two raw expressions, allowing arbitrary transversals on the raw side. Thus it states equivalence of `Matches` with equality of the normalized rows at all indices, and equivalence of $\forall f\,\exists g$ satisfying `Matches` with `Matching.ExistsMatches`. This derived comparison does not construct an endoscopic datum, prove the factor laws, or give an existence theorem for transfer.
