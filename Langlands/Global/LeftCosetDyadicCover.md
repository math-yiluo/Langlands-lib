# Dyadic multiplicity and finite covolume

For a subgroup $Γ$ of a topological group $H$, `HasDyadicCover Γ` asks for a compact set $C$ and elements $a_n$ so that each $x$ has at least $2^n$ distinct translates $γ x$ in $a_n C$ for some $n \ge 0$ depending on $x$. The subgroup acts on the left. A compact covering modulo $Γ$ suffices by using $n=0$.

This criterion is derived from counting translates. In `hasDyadicCover_of_conjugation`, suppose every orbit meets some $a_n C$ and there are $2^n$ distinct elements $u$ of $Γ$ with $a_n^{-1}u a_n$ in a common compact set $K$ for each $n$. Multiplying one representative by those elements gives the desired multiplicity for the enlarged compact set $KC$.

`HasDyadicCover.finite_mass` takes $H$ Hausdorff and second countable with its Borel structure and a left Haar measure $μ$, and $Γ$ discrete. For each $n$, the integral of `translateCount` for $a_n C$ over the Borel fundamental domain $D$ equals $μ(C)$ by unfolding and left invariance. The sum of the counts with weights $2^{-n}$ is at least one everywhere by the cover. Integrating the nonnegative series gives
$$
 μ(D) \le \sum_{n\ge 0}2^{-n}μ(C)=2μ(C)<\infty.
$$
This argument needs no measurable choice of $n$ or of the representatives.
