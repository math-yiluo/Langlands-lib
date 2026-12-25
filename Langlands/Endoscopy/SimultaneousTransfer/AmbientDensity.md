# Density of the ambient matching rows on an auxiliary Levi

`ambientDensity` proves [`AmbientDensityStatement`](Irrelevant.md). It is the
density input for vanishing on an auxiliary Levi whose rational matching sets
are empty. That vanishing is condition (3) of I.4.11, p. 95, of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(`moeglin-waldspurger-2016-twisted-stabilization-1`). Condition (3) asks that
the constant term of the endoscopic component along a Levi $M'$ of an
endoscopic group vanish when $M'$ is not relevant. The space cut out by
conditions (1)–(3) describes the image of transfer in Proposition I.4.11(i),
p. 96. As [`Irrelevant`](Irrelevant.md) explains, `Factors.emptyRestriction`
and `Factors.zeroRestriction` test a stable restriction on the ambient
matching rows, and this test determines the restriction once these rows are
dense. The theorem below supplies that density.

Let $F$ be a nonarchimedean local field of characteristic zero, $G$ a
connected reductive source with a twist $\alpha$ of finite geometric outer
order, and $N$ [norm data](GeometricNorm.md) from $(G,\alpha)$ to
$(H,\theta)$. Let $E$ be an [auxiliary space](Auxiliary.md) of $(H,\theta)$
over $(J,\varphi)$, let $B$ be an auxiliary space of $(K,\sigma)$ over
$(V,\psi)$, and let $W$ be [auxiliary Levi coordinates](AuxiliaryLevi.md)
for $E$ and $B$. Thus `W.down` gives Levi coordinates of $K$ in $H$ and
`W.up` gives Levi coordinates of $V$ in $J$, compatibly with the
projections. The claim is that `W.ambientRows N` is dense in the space
`Regular ψ` of strongly regular $F$-points of the upstairs Levi $V$. A point
$p$ lies in this set when its image $j(p)$ in $J(F)$ is strongly regular,
that is, $p$ lies in `W.up.regular`, and the projection `E.project` $(j(p))$
to $H(F)$ lies in `N.strongLocus`. The second condition says that
$j(p)$ belongs to the [matching rows](MatchingRows.md) `N.rows E`, so its
projection has a strongly regular source witness over $\overline F$.

## Proof

The theorem is the projection `NormDensityStatement.ambient` of
[`NormDensity`](NormDensity.md), applied to `normDensity`, the proof of
`NormDensityStatement` in [`NormDensityProof`](NormDensityProof.md). That
projection is `NormData.ambient_dense` in `NormDensity`. The argument runs as
follows.

1. *Density on the endoscopic space.* The auxiliary space $E$ makes $H$
   quasi-split (`E.downstairs`) and $\theta$ geometrically inner
   (`E.innerDown`). With the hypotheses on $(G,\alpha)$, `normDensity` gives
   that the interior of `N.strongLocus` is dense in $H(F)$.
2. *Pull back to the downstairs Levi.* The group $K$ is connected reductive
   (`B.downstairs`), hence smooth, and $\sigma$ is geometrically inner
   (`B.innerDown`). A point of $H(F)$ lies in `N.strongLocus` whenever one of
   its twisted conjugates by $H(F)$ does (`NormData.strong_conj`). So
   `LeviCoordinates.dense_pull` for `W.down` shows that the inverse image of
   the interior of `N.strongLocus` under the Levi inclusion
   $j : K(F) \to H(F)$ is dense in $K(F)$. Its proof perturbs a regular point
   of a given open set of $K(F)$ to a point $x$ of that open set which is
   also regular in $H$ (`LeviPerturbation.dense_common`). A point of the
   interior close to $j(x)$ is a twisted conjugate of $j(z)$ for some $z$ in
   the open set (`LeviCoordinates.near_image`). Continuity of twisted
   conjugation and the invariance above then put $j(z)$ in the interior.
3. *Pull back to the upstairs Levi.* The projection
   `B.project : V(F) → K(F)` is continuous and open (`B.continuous_project`,
   `B.isOpenMap_project`). So the inverse image $O$ of the set from step 2 is
   open and dense in $V(F)$. The group $V$ is connected reductive
   (`B.upstairs`) and $\psi$ is geometrically inner (`B.innerUp`). By
   `TransitionDensity.dense_regular`, $O$ then meets the strongly regular
   locus of $V(F)$ densely, and the trace of $O$ on `Regular ψ` is open and
   dense there.
4. *Ambient regularity.* By `LeviPerturbation.dense_common` for `W.up`, the
   set `W.up.regular` of points of `Regular ψ` that stay strongly regular in
   $J$ is dense. It meets the open dense trace of $O$ in a dense set.
5. *Identification with the ambient rows.* Let $p$ lie in both sets. Then
   $p$ lies in `W.up.regular`. The compatibility `W.project` of the
   auxiliary Levi coordinates gives
   `E.project` $(j(p))$ $=$ $j($`B.project` $p)$, and the right side lies in
   the interior of `N.strongLocus` by step 3. Hence $p$ lies in
   `W.ambientRows N`. A set that contains a dense set is dense, which gives
   `Dense (W.ambientRows N)`.
