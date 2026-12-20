# Absolute fixed centres in the two elliptic families (proof)

The theorem `pinnedRootFamily` proves `PinnedRootFamilyStatement k Γ D K B E`
for every characteristic-zero nonarchimedean local field $k$, finite group
$\Gamma$, based data $D,K,B$ and real inner product space $E$. The statement
records a convention of J.-L. Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §6.3, pp. 159–164 (`waldspurger-2009-twisted-weighted-fl`):
all fixed dual centres there are computed with the absolute Galois action,
and this action factors through one unramified quotient $\pi$. The proof
reduces the statement to `UnramifiedCoverStatement k Γ`, which the theorem
`unramifiedCover` of the imported module `UnramifiedCoverProof` proves. The
reduction is `pinnedRootFamily_of_unramifiedCover`, which takes that
statement as a hypothesis $h$.

## The absolute fixed centre of one placed torus

Let $M$ be a `TorusPlacedDual D Γ` with datum $M_0$, action $\mu$ and
placement $i$, and let $m$ be a pinning of type `M.Pinning π`, i.e.
`UnramifiedPinning π M.datum M.action`. The absolute fixed centre
`M.absolute m` is the image of `m.fixed` under `i.onTorus`. The fixed centre
`M.fixed` is the image of `LocalDuality.pinnedFixedCentre M₀ μ` under the
same map.

`TorusPlacedDual.absolute_eq_fixed` proves `M.absolute m = M.fixed`. After
unfolding `TorusPlacedDual.absolute`, `TorusPlacedDual.fixed` and
`DualTorusPlacement.fixedCenter`, both sides are images under `i.onTorus`.
The first conjunct of `UnramifiedCoverStatement` for $\pi$, $M_0$, $\mu$ and
$m$ gives `m.fixed = pinnedFixedCentre M₀ μ`, and rewriting with it closes
the goal.

## A placed induction

For a `PlacedInduction D Γ X` $P$ the dual groups $G$, $M$, $M'$ and
$G_s(q)$ are `PlacedDual`s. For such a group $A$, `A.onTorusData.fixed`
is by definition `A.fixed`: both are the image of the pinned fixed centre
of `A.action` under the map `dualProjection A.placement.characters`.

`PlacedInduction.Pinnings.centers_of` proves `p.Centers` for every
`p : P.Pinnings π`. Each of the four equations is first rewritten by
`TorusPlacedDual.absolute_eq_fixed`. It then becomes, definitionally, one
of the fields `P.fixG`, `P.fixM`, `P.fixM'` and `P.fixGs q` of the placed
induction.

## The two families

In `pinnedRootFamily_of_unramifiedCover` let $\pi$, a base `S`, a family
`F` and pinnings `p : F.Pinnings π` be given. The fields of
`EllipticRootFamily.Pinnings.Centers` are proved as follows.

- `twisted` and `barred`: `PlacedInduction.Pinnings.centers_of`, applied to
  the twisted induction `S.P` and to the induction `(F.bar L).P` of every
  barred row.
- `Mε`, `R`, `L` and `epsilon`: `TorusPlacedDual.absolute_eq_fixed`, read
  from right to left, for the placed tori `S.Mε`, `S.R`, `(F.bar L).G` and
  `(F.eps q l).G`.
- `coroots` and `action`: the third conjunct of `UnramifiedCoverStatement`,
  for the barred ambient pinning `p.G` (datum $K$, action `p.barAction`) and
  the simply connected cover `p.Gsc` (datum $B$, action `p.scAction`).
  Applied to the morphism `p.cover`, the integral map
  `S.j.toIntLinearMap`, the index equivalence `p.index` and the cover
  property `p.derived`, it gives the coroot equation
  $j(\check\alpha_i)=\check\alpha_{\mathrm{index}(i)}$ and the
  equivariance of $j$ for the inverse coweight equivalences. These are the
  two fields, since `S.j.toIntLinearMap` and `S.j` have the same values.

The remaining fields of `p` (the identity ambient placement, the
description of the range of $i$ and the injectivity of $i$) are not used.

## The theorem

`pinnedRootFamily` applies `pinnedRootFamily_of_unramifiedCover` to
`unramifiedCover k Γ`. It uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
