# Values of the cameral comparison on a formal disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.8, pp. 67–68, compares the regular centralizer `J_a` of a Hitchin
parameter `a` on a curve with its finite type Néron model `J♭_a`, and on a
formal disc of the curve this comparison is the local one of §3.8. The module
`Langlands.Ngo.Hitchin.CameralDiscChart` builds, on a formal disc `d`, the disc
comparison `DiscChart.rootComparison` from the points of the pulled-back
line-twisted centralizer to the root points over an arc `a₀`, using a line frame
`r` of `D` on the disc and a frame `s` of the cameral torsor. This module
computes the values of that comparison in the frames used to evaluate the
line-twisted group on the whole curve: frames of the twisted cameral cover read
in a line frame (`framedTop`, in `Langlands.Ngo.Hitchin.TwistedTorusEvaluation`).
Its definitions are auxiliary points, frames and tests over the disc; its
theorems are identities between evaluations.

Throughout, `L` is an algebra over `PowerSeries K`, `x` is an `L`-point of the
disc group `DiscChart.discGroup E D h a d`, `u` is a cameral evaluation of the
untwisted group with `u.IsRoot`, and `hp` says that the split quotient
coordinate of the chart of the disc point in the frame `s` is the arc `a₀`.

## Reading the comparison in a frame

- `DiscChart.rootComparison_joint hp he L x g p hs χ`: let `g : U ⟶` the affine
  test `Spec L` of the disc, and let `p` be a cameral frame over the composite
  of `g` with the chart of the disc point whose outer frame is the pullback of
  `s` (`hs`). The evaluation `u.eval p` of the untwisted point determined by
  `x` at the character `χ` equals the value of `rootComparison` at `x` and `χ`,
  transported along the identification
  `Cameral.AffineChart.testIso` of the affine test with `L` and then mapped by
  the joint evaluation `Cameral.FixedChart.joint` of `p`. The proof is
  `Cameral.FixedChart.equiv_spec` for the frame family of the point, followed by
  cancelling `testIso.hom` against `testIso.inv`.
- `DiscChart.eval_relabel e p y y' hy χ`: evaluation in a frame depends only on
  the underlying morphism of the parameter: relabelling the frame along an
  equality `e : c = c'` of parameters and replacing the point by one with the
  same underlying morphism (`hy`) does not change the value.

## Tests of the twisted base over the disc

Fix `L` and a test `V` of the twisted base `E.twistedBase D` with a map
`q : V ⟶ DiscChart.test E D a d L` to the affine test of the disc, so that `V`
lies over `Spec L` and hence over the disc.

- `DiscChart.testPoint L x`: the point of the line-twisted group
  `h.commGroup` over the affine test, obtained from `x` by the two base-change
  bijections along `d.map` and `a.left`.
- `DiscChart.testFrame L q`: the line frame on `V` obtained by restricting `r`
  along `q` and the projection `DiscChart.proj` of the affine test to the disc.
- `DiscChart.testFrame_chart L q`: in this line frame, the base point of `V`
  reads as `q` followed by the chart of the disc point.
- `DiscChart.discTest L q`: the map, with underlying morphism `q.left`, from `V`
  regarded over the untwisted Chevalley base (through the chart of
  `testFrame`) to the affine test of the disc;
  `DiscChart.discTest_chart` says that the base point of this object is
  `discTest` followed by the projection to the disc and the chart of the disc
  point.

Now let `P` be an object over the curve with a frame `sP` of the cameral
torsor, and `f₀ : d ⟶ P` with `ρ.F.map f₀.op sP = s` (`hsf`).

- `DiscChart.discFrame sP L q F`: for a frame `F` of the twisted cameral cover
  over `V` with outer map to `P`, the cameral frame obtained by reading `F` in
  the line frame `testFrame` (`RegularTorusFrame.untwistTop`) and expressing its
  toral lift in the outer frame (`RegularTorusFrame.cameralTop`), relabelled
  along `discTest_chart` so that it lies over `discTest`.
- `DiscChart.discFrame_s`: if the outer map of `F` is `q` followed by
  `Spec L ⟶ d` and `f₀` (`hw`), the outer frame of `discFrame` is the pullback
  of `s` along `discTest`, as `rootComparison_joint` requires.

## The evaluation in a line frame on the disc

- `DiscChart.framedTop_disc hp he L x q F hw hsf χ`: the evaluation
  `framedTop sP E D u h F (testFrame L q)` of the point `q ≫ testPoint L x` at
  `χ` equals the value of `rootComparison` at `x` and `χ`, transported along
  `testIso` and mapped by the joint evaluation of `discFrame`. The proof
  identifies the coordinates of the point in the line frame `testFrame` with
  the untwisted point of `x` pulled back along `discTest`
  (`coord_restrict`, `GroupDilation.coord_total`, `DiscChart.untwist_left`) and
  then applies `eval_relabel` and `rootComparison_joint`.
- `DiscChart.liftMap_discFrame L q F hw hsf i y G hG hb`: suppose the toral
  point of `F` factors as `G ≫ y` (`hb`), where `y` is a point of the twisted
  toral space `E.twistedSpace D` over some `i : Z ⟶ d`, and `G` lies over the
  projection of `q` to the disc (`hG`). Then the toral lift
  `Cameral.FixedChart.liftMap` of `discFrame` is `G` followed by the toral
  coordinate `DeltaCodimension.DiscCover.spacePoint E r s i y` of `y` in the
  line frame `r` and the outer frame `s`. The proof compares the outer frames
  through `discFrame_s` and the toral points through the naturality of line
  twist charts (`LineTwist.chart_natural`, `LineFrame.restrict_comp`), then
  uses `DeltaCodimension.DiscCover.spacePoint_natural`.
- `DiscChart.joint_discFrame_tmul hp L q F hw hsf i y G hG hb b t'`: under the
  same hypotheses, the joint evaluation of `discFrame`, composed with
  `testIso.inv` on the second tensor factor, sends `b ⊗ t'` (with `b` a toral
  function and `t' ∈ L`) to the pullback along `G` of the value of the toral
  coordinate of `y` at `b`, times the pullback along `q` of the global function
  of `Spec L` corresponding to `t'`. This is `Cameral.FixedChart.joint_tmul`
  with `liftMap_discFrame` and `Cameral.FixedChart.coord_pre`.

Together, `framedTop_disc` and `joint_discFrame_tmul` express the evaluation in
line frames over the disc of a point of the disc group through the value of
`rootComparison` and the toral coordinates of a point of the twisted cover
over the disc. This module does not itself compare a global comparison map with
`rootComparison`; it supplies the frame computations such a comparison on the
disc uses.
