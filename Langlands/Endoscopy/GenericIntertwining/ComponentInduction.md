# Smooth induction and the two components

This module implements the smooth induction argument of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Lemma 2.1.3, p. 35. The group $G$ has an
open subgroup $H$ and a reflection $\epsilon$ as in `Component.Reflection`.
The representations on the inducing subgroups are the full coefficient
actions. For normalized parabolic induction the coefficient action includes
the half modulus and the inflation of the Levi representation.

For a smooth $H$-representation $\sigma$, `values` sends a section of
$\operatorname{Ind}_H^G\sigma$ to $(f(1),f(\epsilon))$. These values
determine the section by left covariance. They can be prescribed independently
by adding a section supported on $H$ to the right translate by $\epsilon$
of a second such section. The supported section is the unit of compact
induction followed by the inclusion into smooth induction.
`induced_pieces` gives the resulting two conjugate summands, and
`through_pieces` transports them along any equivalence of representations.
Conversely, if $j$ and $\rho(\epsilon)j$ exhibit such a pair in $\rho$,
`inductionEquiv` sends $f$ to
$j f(1)+\rho(\epsilon)j f(\epsilon)$. The proof checks the intertwining
property separately for elements in the two cosets.

* If $P$ meets both components then $G=PH$. `coveredEquiv` applies
  `openSubgroupInductionEquiv` to identify restriction to $H$ with induction
  to $H$ from $P\cap H$.
* If $Q\le H$, `stageInclusion` first induces from $Q$ to $H$ and uses
  `smoothStagesEquiv` to realize the first summand in induction from $Q$
  to $G$. `stageInclusion_eval` verifies extension by zero, and
  `stage_pieces` gives the direct sum with its translate.
  For a preserved Whittaker datum with $U\le H$, `stage_finrank` proves
  that the dimension doubles whenever the inner dimension is finite.
* If $Q\le P$ and the coefficient representation on $P$ has conjugate
  pieces for $Q$, with the corresponding open subgroup and reflection,
  `flatten` combines `inductionEquiv` with induction in stages to identify
  induction from $Q$ to $G$ with induction from $P$ to $G$. This permits
  the preceding calculation with $Q=P\cap H$.

Connected heredity and the geometric identification of the parabolic
coefficient actions with the indicated restrictions are separate inputs.
