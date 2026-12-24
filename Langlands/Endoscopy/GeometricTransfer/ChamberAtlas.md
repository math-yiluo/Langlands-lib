# Simultaneous cutoffs and detection of regular germs

Suppose an orbital quotient $A.Q$ has `SmoothParameter` $r$ centered on
$S$. Let $P:E\to A.Q$ be a continuous linear map from a fixed stage.
`ArchOrbital.Chamber.Atlas` supplies the following data.

* In every chart an open regular region has an index map realizing the
  smooth chamber extension near zero. On that region the parameter has
  smooth homogeneous coordinates $q_d$ with common positive degrees,
  detecting the origin. Along each specified ray the parameter agrees
  with these coordinates for all sufficiently small positive times.
* The image of $P$ contains every family of orbital values vanishing for
  $\|r\|>R$, for some fixed $R>0$.
* Small uniform bounds on finitely many orders of chart derivatives on
  these regions suffice for membership in each given zero neighborhood
  in $E$.

For finite-dimensional parameters, `Atlas.lift` multiplies by the common
`weightedBump` $m_{c,t}$. This acts on the quotient and is one near zero.
Its support lies in $\|r\|\le tc$ for $0<t\le1$, hence the resulting
family lifts to $E$ for sufficiently small $t$. The lift agrees with the
original family as a regular germ. For finitely many finite-dimensional
charts, `Coordinates.shrinking` gives a common $c>0$ such that all these
pullbacks satisfy the derivative estimates with loss $i$ at order $i$.

For a $T_1$ stage, this also proves detection of germs. If two families
agree near zero in every region, cut off their difference with $t$ small
enough to leave zero throughout each region. All derivatives there vanish
by openness. The lift belongs to every zero neighborhood, so it is zero
by `Atlas.eq_zero`. The two original families therefore agree as germs.
This supplies `Patches` and thus `Stage`.

`Atlas.ray_over` follows by convergence of the homogeneous coordinates
to zero along rays. When the stage is also complete and first countable
with uniform addition and continuous scalar multiplication,
`Atlas.coefficients` gives closed sampled Taylor coordinates on the local
quotient. `Atlas.injective` proves separation by all the regular rays.

This is a sufficient criterion for the chamber argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.2, pp. 121–124. It assumes the local coordinate descriptions
and stage topology for the orbital space under consideration.
