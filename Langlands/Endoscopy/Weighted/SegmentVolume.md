# Projected volume after adding segments

`SegmentVolumeStatement` isolates the convex geometry behind the root factors of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, p. 194 and II.3.2, pp. 281–282. It gives a geometric calculation for the nonnegative parameters in the weight product of Arthur, *The local behaviour of weighted orbital integrals*, §5, pp. 247–249. The assertion is an auxiliary Euclidean identity. There are no root or chamber assumptions here.

Let $K$ be the convex hull of a finite list $Y$ projected orthogonally to $V$, with Euclidean volume measured in $V$ as in `projectedWeight`. For $t\ge 0$, `ends` lists each point and its translate by $tx$ before projection. The new projected hull is $K+[0,t\pi_V x]$. `OneSegmentStatement` gives its volume as

$$
 \operatorname{vol}_V K + t\|\pi_V x\|\operatorname{vol}_{V\cap x^\perp}(\pi_{V\cap x^\perp}K).
$$

If the projection of $x$ is zero the hull is unchanged. Otherwise split $V$ orthogonally along the projected direction. A nonempty fiber is a compact interval, possibly a point. Adding the segment increases its length by $t\|\pi_V x\|$ and leaves empty fibers empty. The projection of $K$ records exactly the nonempty fibers, giving the formula by Fubini.

For a finite set $A$ of indices, `corners` lists the translates of $Y$ obtained by choosing either endpoint of each segment. `SegmentsStatement` sums `piece` over $s\subseteq A$. Each summand multiplies the Gram volume of the projected vectors indexed by $s$, the product of their parameters, and the volume of the original list projected to $V\cap\operatorname{span}(x_i:i\in s)^\perp$. The empty subset contributes the initial volume. Dependent projections contribute zero. The formula follows by adjoining one index at a time and using the Gram volume identity for a first column followed by columns projected perpendicular to it. It also permits the zero subspace, with the Euclidean measure of a point there equal to one. Negative segment parameters require a separate polynomial argument for spectral weights.
