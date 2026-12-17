# Stabilizer points of a Kostant section over the toral base

Module: `Langlands.Ngo.CameralJPointToral`, namespace `Langlands.Ngo.CameralValues`.

Let `G` be an affine group scheme over `Spec k` with split pinning `p`, let
`R = toralInvariants k p.rootDatum`, and let `ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G`
be a section with stabilizer `J = regularCentralizer b ε`, a group scheme over `Spec R`. The
base `toralBase k p.rootDatum` is `Spec R` over `Spec k`. The map
`Cameral.jPoint b ε A : J(A) → G(A)` (module `Langlands.Ngo.CameralSectionPoints`) is
composition with the inclusion of `J` into the base change of `G` to `Spec R`, followed by the
identification of points of the base change with points of `G`. Its formula
`Cameral.jPoint_left` writes the underlying scheme map with the pullback projection along
`algebraBaseMap k R`.

`jPoint_left_toralBase b ε a'` gives the same formula for `a' ∈ J(A)`, where `A` is an
`R`-algebra (and compatibly a `k`-algebra). It states that
`(a' ≫ i_J).left ≫ pullback.fst G.X.hom (toralBase k p.rootDatum).hom` equals
`(Cameral.jPoint b ε A a').left`. This is the form of the conjugation condition in
`Cameral.IsComparison`.

The proof is `Cameral.jPoint_left` read backwards. The two pullback projections agree by
unfolding `toralBase` to `Spec R`. The kernel check of this identification is long, so it is
done once here under a raised heartbeat limit.
