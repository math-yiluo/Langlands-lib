# Extending motion across a change of chart

`FacetCrossExtensionStatement` asks to extend a motion of the subgroup to one of the ambient group across two different geometric charts. The reduction below uses this to compare the two Levi heights in `LeadingHeightMotionStatement`.

## The extension problem

Fix a based datum $D$, root sets $S\subseteq R$, and a finite residue field $k$. Assume `WaldspurgerGood N (ringChar k)` and $\operatorname{rank}_{\mathbb Z}D.X\leq N$. Over a nonarchimedean local field $F$ with the given field frame, tame frame and grading, let $C$ be a chart for $R$ normalized by a system of words and realizing the transport $t$. Let $i$ embed the chart group of $M$ for $S$ in that of $C$, with `C.Restricts M h i` for $h:S\subseteq R$. In particular the charts share the geometric torus and their Lie coordinates agree on the subsystem.

Let $g$ be a geometric point of the subgroup fixed by the Galois subgroup fixing the tame field. Suppose the ambient chart changed by $i(g)$ realizes $s$. For rational positions $v,w$ satisfying `t.Position v` and `s.Position w`, respectively, the assertion is

$$
 M.\mathrm{CarriesTo}(g,v,w,m)\quad\Longrightarrow\quad
 C.\mathrm{CarriesTo}(i(g),v,w,i(m))
$$

for every rational subgroup element $m$. Both predicates use the equations on rational characters, including the valuation of the geometric conjugator, and the equivalence of the split Lie bounds at every rational depth. In the conclusion the Lie bounds include the roots in $R\setminus S$.

This is an internal extension of the forward direction of `FacetExtensionStatement`, motivated by the factorization in `LeadingHeightMotionStatement`. The subgroup calculation changes charts before the factorization takes place in the ambient group. Taking $g=1$ and $s=t$ gives the ordinary extension used for the centralizer, as proved in `LeadingMotion.extend`. The module leaves `FacetCrossExtensionStatement` itself as a hypothesis.

## Reduction of height motion

`leadingHeightMotion_of_crossExtension` assumes `FacetPositionDescentStatement` in the first field, `FacetAcrossStatement` for the pair, and `FacetCrossExtensionStatement` in each field. It proves `LeadingHeightMotionStatement` with the reference elements chosen before the centralizer moves. The following argument uses the notation of that statement, suppressing primes in calculations valid in either field.

1. **Lift positions.** Given a subsystem position $x$ and an ambient base position $v$ admissible at the same depth, `liftPosition` adds to $v$ the average of $x-v$ over the finite image of the ambient weight action. The image has order prime to the residue characteristic by `not_dvd_card_of_lattice`, so the new position is tame. The average is invariant, hence the result satisfies the ambient position equations. The shifts of the two positions agree on subsystem roots. Thus the displacement is invariant on these roots, and the average preserves the values of $x$ there. It also preserves the values on fixed characters. In particular `Chart.Restricts.weight_restrict` covers the rational characters of the subgroup.
2. **Find two subgroup moves.** For an admissible position $z$ of the changed ambient chart, `paired` uses `subsystemTransportStatement` and uniqueness of restriction to obtain matching subgroup transports in both charts. `descend` applies position descent in the first field from the chart changed by $g$, using $g^{-1}$ to return to the original chart. The geometric witness for the starting Lie bounds is $g^{-1}$ itself. `reverse` inverts the resulting rational element, reversing both the character equation and the adjoint action. Lifting its source by step 1 gives an ambient admissible source $v'$ and preserves the subgroup motion to $z$. The comparison `FacetAcrossStatement` applied to the subgroup with its identity inclusion now supplies moves $p,p'$ from $v'$ to $z$ in both fields.
3. **Fix the origin.** First use step 2 with $z=w$, the initial target of the ambient representatives. Denote the common source by $z_0$ and the subgroup elements by $p_0,p'_0$. Keep these as the reference elements for all subsequent moves.
4. **Compose and factor.** Given a pair of centralizer moves $m,m'$ to $w'$, lift $w'$ to an admissible $z$ for $s$ using base $w$. By `carries_lift` these elements still carry $w$ to $z$ in the centralizer. Ordinary extension followed by `Chart.CarriesTo.left_iff` gives an ambient move $a(m)n$ from $v$ to $z$ across $i(g)$. Apply step 2 at $z$ and extend $p$ across $i(g)$. The quotient $y=i(p)^{-1}a(m)n$ carries $v$ to $v'$ in the original chart. Indeed `quotient` cancels the common geometric term in the heights and composes the split bounds.
5. **Compute common heights.** On rational subgroup characters, `height_sub` cancels the valuation of $g$ between $p$ and $p_0$. The resulting difference is evaluation of $(z-v')-(w-z_0)$. On ambient characters the height of $y$ is evaluation of $v'-v$. Both displacements are common to the two fields. `displacement` extends each form to a real cocharacter, uses the inverse of the given frame and projects orthogonally to `t.flat e S` and `t.flat e R`, respectively. The frame is invariant, and the restrictions of the rational characters are fixed by the relevant reflections and by descent. Hence `Transport.eval_orthogonalProjection` gives `eval_displacement`, so these projections have exactly the required character values. `factor` combines these computations into the two `HeightMotion` assertions.
