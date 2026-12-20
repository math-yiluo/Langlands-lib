# Constructing the common integral line

`MainDiagram.CompactIntegralStatement` is a sufficient criterion for the
common raw family used in Step 3 of Theorem 6.5.1 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, pp. 115–116, with
the normalization of §1.7, pp. 25–26.

Use the compact diagram with maximal map $M_s$ and bottom map $B_s$.
The multipliers $a,b$ are `StarFactors.maximalMultiplier` and
`StarFactors.refinedMultiplier` for the same base measure, pure grade and
inversion fields. For each of $M_s$ and $B_s$ assume a nontrivial entire
common denominator for point evaluations on the shared compact subgroup,
as specified by `Series.ClearedValues`.

Take a reflection with closed refined Levi. The Haar measure on the
maximal radical gives the maximal quotient measure $\nu$ by projection
and the refined quotient measure $\nu_0$ by projection after a lift with
the same radical classes. On a nonempty open subset $A$ of the parameter
line require `ChamberModels` at every point. This supplies the inducing
representations, the inducing embedding with its two inclusion maps and
four changes of model respecting those inclusions. In these models each
operator separately has the prescribed integral formula
$$
  t M_s f = a(s) J^{\mathrm{out}}(u f),\qquad
  t_0 B_s f_0 = b(s) J^{\mathrm{in}}(u_0 f_0).
$$
Here $u,u_0$ are the two source identifications and $t,t_0$ the target
identifications. The two integrals use the same representative and their
respective measures $\nu,\nu_0$. No relation between their values is assumed.

At each point of $A$, on a punctured neighborhood, the pair
$(a^{-1} M,b^{-1} B)$ satisfies `Raw.Convergent` for those very measures.
There exists an `IntegralLine` for the two multipliers and the specified
compact charts, including meromorphy of the two raw composites and a common
punctured neighborhood of zero for their continuity. The hypotheses leave
the convergence region and the common denominators to be established in
any application.
