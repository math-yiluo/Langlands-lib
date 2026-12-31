# Projecting the ordinary height and taking fixed real points

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1, p. 425, define the group height for the twist by projecting the ordinary group height onto the fixed space. The characterization by invariant characters on p. 426 determines this projection without a choice of metric. `FixedSplitProjectionStatement` makes the projection and its consequence for the real split subgroups explicit.

Take a connected reductive group over $\mathbb R$ with affine underlying scheme and locally finite type structure morphism. Let $\theta$ have finite geometric outer order, $A$ be an ordinary split center and $C$ a split center for the twist. There is a unique real linear map $P$ from the cocharacter space of $A$ to that of $C$ preserving evaluation of every $\theta$-invariant rational character of $G$. This is `IsSplitProjection A C P`. For any endomorphism $d$ on $A$ inducing the twist under the inclusion and any $u:C\to A$ over $G$, the map satisfies
$$
 P d_* = P,\qquad P u_* = 1.
$$
The comparison of split centers in `MW.splitCenterStatement` identifies the image of $u_*$ with the fixed space in these coordinates. Applying $P$ to any ordinary group height satisfying the character equations gives the height for the twist.

The theorem identifies `realSplitPart C` with the fixed points of $\theta$ in `realSplitPart A`. Both sets are defined using images of real identity components. The projected height is injective on the fixed directions, which is the key to passing from vectors to these points.

Finally take a `RealReductiveGroup` presentation of the real points whose ordinary split subgroup is `realSplitPart A`. This last identification is a hypothesis. The subgroup `fixedSplit` used for elliptic parameters in the rational chart then equals `realSplitPart C`. Every spectral `Height` whose group map is the specified logarithmic height in real coordinates satisfies `Height.SplitCoordinates` for this presentation.
