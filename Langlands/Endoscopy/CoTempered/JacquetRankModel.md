# The rank data of a Jacquet step from the smaller presentation

Module `Langlands.Endoscopy.CoTempered.JacquetRankModel`.

Source: Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), §7.4 "The inductive case (a)" and §7.5
"The inductive case (b)".

In cases (a) and (b) of the induction for the scalar equation (⋆) the representation `π₀` of
the inducing group is replaced by a representation of a smaller group of the same family. The
GL block `ψ_GL` stays the same, and the new inducing member has the Arthur parameter whose
tempered swap is `residualA φ₀ ρ d t m` in (a) and `residualB φ₀ ρ d m` in (b)
(`Langlands.Endoscopy.CoTempered.JacquetBlocks`). In the Library the data of this replacement
at a one-block presentation `q` of a smaller key `y` is the structure `JacquetRank T q`
(`Langlands.Endoscopy.CoTempered.JacquetRank`): a rank change of the ambient groups, the GL
block of `q` identified with that of the original presentation, and two parameters `ψ₀`, `φπ₀`
of the new inducing member, written in the Weil coordinates of the original common closure.

The present module builds `JacquetRank T q` from the smaller presentation itself. The rank
change is derived from the degree balance of the two presentations, and in (a) and (b) from
the dimension count of the removed and added blocks. The Arthur parameter `ψ₀` is a
representative of the class of the residual of `q`, read through the Weil coordinates of the
original data carried to the residual group of `q`. The ordinary parameter `φπ₀` is an input.

## Contents

- `sourceHom e`: for an isomorphism of topological groups `e : G ≃ₜ* H`, the homomorphism
  `ASource nonarchimedean H →* ASource nonarchimedean G` that applies `e⁻¹` to the Weil
  coordinate and keeps both `SL₂` coordinates.
- `transportA e ψ`: an A-representation `ψ` of degree `N` on the source of `G`, composed with
  `sourceHom e`, as an A-representation of degree `N` on the source of `H`. The conditions of
  `IsA` (semisimple values and continuity on the Weil group, algebraicity in the `SL₂`
  coordinates, relatively compact image of the Weil group) are carried along `e⁻¹`. `transportA_apply` states its value: at `((w, d), a)` it is the value of `ψ` at
  `((e⁻¹ w, d), a)`, by definition.
- `change_of_residual q hp hq i j block same degree`: let `p` and `q` be presentations of the
  keys `x` and `y` with one GL block each (`p.t = 1`, `q.t = 1`) and the same GL block
  (`q.gl j = p.gl i`). If the residual groups are in the same family and
  `p.residual.G.degree = q.residual.G.degree + 2 * m`, then `RankChange x.G y.G`. The ambient
  degrees are the residual degrees plus twice the dimension of the GL block
  (`Presentation.balance`), so they differ by the same `2 * m`; the family relation of the
  ambient groups is obtained through the families of the presentations (`Presentation.same`).
- `degreeA X T C q lower`: for case data `X`, key data `T : StarKeyData X.D B p` and a chain
  `C : StarChain X.φ₀ X.p₀` (the conditions of Lemma 7.2.3), if the residual degree of `q`
  equals the standard dimension `JacquetBlocks.dim X.dim (residualA X.φ₀ C.ρ C.d C.t C.m)`,
  then `p.residual.G.degree = q.residual.G.degree + 2 * (X.dim C.ρ * (C.m + (C.t − C.d)/2))`.
  The proof combines `T.degree₀` and `X.degree` (the residual degree of `p` is the standard
  dimension of `X.φ₀`) with `JacquetBlocks.dim_residualA`. Its hypotheses come from the chain:
  `(ρ, d)` and `(ρ, t)` are blocks of `X.φ₀` (`C.mem`), so `0 < C.m`; `2 ≤ d ≤ t` and the
  parity condition are fields of `C`.
- `degreeB X T C q lower`: the same in (b), with `residualB X.φ₀ C.ρ C.d C.m` and the decrease
  `2 * (X.dim C.ρ * (C.m − 1))`, from `JacquetBlocks.dim_residualB`.
- `changeA`, `changeB`: `change_of_residual` with the degree relations of `degreeA` and
  `degreeB`, for a one-block presentation `q` with the GL block of `p` and a residual group in
  the family of the residual group of `p`.
- `ofResidual T q change one j block φπ₀`: the structure `JacquetRank T q` with the given rank
  change, the given GL block identification and ordinary parameter `φπ₀`, and
  `ψ₀ := transportA M (q.residual.ψ.val.out)`, where `M` is the Weil coordinate map
  `((T.field.atRank change.same).atRank q.same).move` of the original data at the residual
  group of `q`. Its field `inducingParam` is witnessed by the representative
  `q.residual.ψ.val.out` itself: its class is `q.residual.ψ.val` (`Quotient.out_eq`) and its
  values agree with those of `ψ₀` at the moved Weil coordinate.
- `ofResidual_ψ₀`: the value of `ψ₀` at `((M w, d), a)` is the value of the representative
  `q.residual.ψ.val.out` at `((w, d), a)`.
- `ofResidual_φπ₀`: the ordinary parameter is the given one, by definition.

Since `RankChange` is a proposition, `ψ₀` does not depend on the proof of the rank change that
is passed to `ofResidual`.

## What the module does not contain

The module does not construct the smaller presentation `q`, the ordinary parameter `φπ₀`, or
the identification of the residual degree of `q` with the dimension of `residualA` or
`residualB`; they are hypotheses. It states no relation between the Arthur shapes of the
original and the smaller data.
