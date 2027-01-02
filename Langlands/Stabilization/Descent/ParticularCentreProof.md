# The full Weyl group at every geometric origin

`PrenormParameters.particularCentre` proves
[`ParticularCentreStatement`](ParticularCentre.md) for the coordinates of
any `M : Model A D` of a particular triplet `X`. The argument concerns
all geometric origins, before imposing Galois invariance.

## Finiteness of the origins

Put $K=\overline F$. The hypothesis `X.Particular` supplies an isomorphism
of the group of $X$ with the restriction of scalars of a simply connected
semisimple group $H$ over a finite extension $E/F$. In `chart_semisimple`,
compose the inverse of `D.groupIso` with the base change of this isomorphism
and `AffineWeil.embeddingProductIso`. This identifies the group of the
chart over $K$ with
\[
  \prod_{\tau:E\hookrightarrow_F K} H\times_{E,\tau} K .
\]
The extension is separable in characteristic zero. Each factor is semisimple
by `isSemisimpleFieldExtension`, and `IsSemisimple.pi` gives semisimplicity
of the finite product. This is the only step that uses particularity.

The scheme centre is therefore finite. Its $K$-points form a finite set by
`finite_rationalPoint_of_isFinite`. Since $K$ is infinite and the group is
connected reductive, `infiniteFieldCenterComparison` identifies their image
with the abstract centre of the group of $K$-points. Transport along
`geomEquiv` gives finiteness in the chart's point coordinates. The inclusion
of the framed torus is injective, so its subgroup `centre A` embeds in this
finite centre. Its quotient `Origin A` by the central twist differences is
finite as well.

## The action on a central parameter

Choose a central torus element $z$ representing $e$. By `M.present_mk`,
`M.present 1 e` is the conorm of $z$. Given a Weyl element $w$, choose a
normalizer representative $n$ from the definition of `A.T.weyl`. The
`Carries` relation expresses $w$ on this conorm by the torus element whose
image is $nzn^{-1}$. Centrality and injectivity of the inclusion identify
that element with $z$. This proves `fixes_origin`.

## The Weyl group of the connected centralizer

Apply `fixedWeyl` to the given framed torus. It realizes every Weyl action
by a geometric point of a quasi-split subgroup fixed by the twist.
At the pinned origin the adjoint automorphism is the twist itself, so
`mem_connected_one` factors the geometric inclusion through the full
centralizer by its fixed subgroup property. The source remains connected
over $K$. Hence `IdentityComponent.factor` factors this map through the
neutral component. On geometric points `WeylRestriction.point` identifies
the resulting images with the representatives supplied by `fixedWeyl`.
Thus `A.localWeyl 1` contains the whole ambient Weyl group.

For $e_0=[1]$, the point $1$ represents `M.present 1 e₀` by `M.present_mk`.
The equivalence `M.central_iff` now puts every Weyl element in
`M.central (M.present 1 e₀)`. Finally `M.generated` expresses the subgroup
at `M.present t e` as the closure of reflections selected by signed norm
tests on $t$ alone. Taking $t=1$ gives the same subgroup for $e$ and
$e_0$, proving `central_origin` for every $e$.
