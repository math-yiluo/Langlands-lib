# Simultaneous GL heads for two endpoint deletions

This is a GL construction for the use of AGIKMS, §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176. It records the heads and their two extremal singleton factors in the arrangement used by `StarHeadPairStatement`.

Write $e_j=(j-1)/2$ in the reals. Let $A$ be a supercuspidal representation of positive rank $n$ over a $p$-adic field. Assume $A$ is equivalent to its pullback by the GL automorphism $a$ obtained from a bicontinuous field automorphism and inverse transpose. For $d\ge 2$ take actual twists $P,Q$ of $A$ at $e_d,e_{d-2}$, respectively. All intervals in the table refer to consecutive exponents on the cuspidal line of $A$.

| Model | Segment | Last member | First member |
| --- | --- | --- | --- |
| $S$ | $[-e_d,e_d]$ | $P$ | $a^*P$ |
| $X$ | $[-e_d,e_{d-2}]$ | $Q$ | $a^*P$ |
| $Y$ | $[-e_{d-2},e_d]$ | $P$ | $a^*Q$ |
| $J$, if $d>2$ | $[-e_{d-2},e_{d-2}]$ | $Q$ | $a^*Q$ |

`StarSegmentCutsStatement` produces all the models in the table. Each row of `StarLinearSegment.Cuts` uses `Sides` to specify an actual head of the segment of length $l$ on $\mathrm{GL}_{nl}$ and actual heads of its singleton endpoints. Both further deletions give the same interior segment with the same chosen model. At $d=2$, $J$ is absent and $Q$ has exponent $-1/2$. The assertion is independent of the realization of parabolic induction on the classical group.
