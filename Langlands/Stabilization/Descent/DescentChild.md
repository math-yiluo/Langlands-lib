# Eligibility of a prescribed central child

`DescentChild.EligibilityStatement` isolates a step in the use of the
central lift in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.9.7, pp. 931–932. The conclusion is the conjunction
used for indexing in VII.5.3, p. 817. It concerns the assigned auxiliary
occurrence `j` and the given pair `q` before forming a triple. This is a
derived statement. This file gives the statement and its chart hypotheses.

## Realizations

In `Readout` the pinned action on the child's torus is the identity.
The rational twisted chart can still have an inner twist. In the group
over the algebraic closure, the image `b` of each origin therefore obeys
`b θ(g) = g b`, where `θ` denotes the twist of the rational chart.
Translation by a central torus element acts by left multiplication. These
are the inner case of the torus and origin coordinates of VII.1.1, p. 749.
The `read` hypothesis ties those coordinates to the stable parametrization
(VII.1.2 (5) and VII.1.3, p. 756). Each rational stable class has a point
`a` in that orbit and a pair `r` representing its given parameter, with a
presentation `(t,e)` of `r.mu` such that `g⁻¹ a θ(g)` is the product of
the geometric images of `t` and `e`. The equality uses extension of `a` to
the algebraic closure. No preferred representative of a class is required.

`Geometry E j` uses that reading on the actual child and the following
outside data on the system of `E`.

* `OutsideChanges` includes the general criterion of VII.1.5–6,
  pp. 760–761, at every index. Under the good root tests it identifies
  the level condition with integrality of the torus parameter and the
  inertia test at all omitted finite places. It also includes comparison
  of the integral torus orbits, unramified shifts and commutation of the
  changes with localization as in VII.1.7, pp. 764–765.
* `DescentRootPlaces.Charts` specifies the actual local root comparisons
  for those same changes, including the pullback alternatives for the
  ordinary child roots. The root and level data both use `E.R`.

## Scope

Take a parent `p` whose centralizer Weyl subgroup is the whole Weyl
group and whose class passes the parent `GoodLevel` test. The latter
hypothesis makes explicit the restriction on the bad places of the
parent with its level in VII.9.7. Fix `V` throughout. At the selected
index assume that `q.mu` comes from a Galois-fixed origin parameter,
`q.omega` is trivial and the torus map of `E.P.norm E.i j` sends `q.mu`
to `p.mu`. The conclusion `E.eligible (.inl j) q.classOf` uses both the
ellipticity of the model stored by `E.D` and the root and level test for
the child in `E.R`. In particular, level membership concerns the specified
level sets and the specified local class parameters. No nonvanishing or
triple hypothesis occurs. The statement does not assert the existence of
the occurrence, the pair, or the chart data for arbitrary expansions.
