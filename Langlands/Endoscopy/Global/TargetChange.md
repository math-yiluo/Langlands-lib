# Matching rows under a change of endoscopic target

`Langlands.Endoscopy.Global.TargetChange` compares the matching relation of the module
`Langlands.Endoscopy.Global.LocalMatching` for two targets `B` and `B'` of the same source `A`.
It does this at one place, and on the product over the archimedean places of
`Langlands.Endoscopy.Global.JointMatching`.

## Mathematical origin

Arthur's global transfer (*A stable trace formula I*, §4, p. 58) is stated for auxiliary data
$(\widetilde G',\widetilde\xi')$ of an endoscopic datum. A second choice of auxiliary data gives a second
target group, with transfer factors and stable orbital integrals that differ from the first
by scalars on corresponding strongly regular points. Langlands and Shelstad explain how the
factors change when one passes to a central extension (*On the definition of transfer
factors*, §4.4). Whatever the source of the scalars, the matching relation then carries over
from one target to the other. This module proves that implication. It assumes the
comparisons of factors and of stable orbital integrals as hypotheses and does not derive
them from auxiliary data.

## At one place

Fix `A B B' : LocalTestData v` and loci `L : LocalLocus A B`, `L' : LocalLocus A B'` with
factors `d : L.Factors`, `d' : L'.Factors`. Take a map of rows `j : L'.regular → L.regular` and
scalars `c : L'.regular → ℂ` with

  `hΔ : ∀ q p, d'.Δ q p = c q * d.Δ (j q) p`.

* `Classes.transport h S`: when two rows have the same image (`h`), class representatives
  `S` for one are representatives for the other, with the same finite set.
* `image_iff`: under `hΔ`, if `c q ≠ 0` then the row `q` of `L'` and the row `j q` of `L`
  have the same image. This follows from `Factors.support`, since the factors vanish exactly
  off the image.
* `sum_comparison`: for any representatives `S` of `j q` and `S'` of `q`,
  `sum d' a q S' = c q • sum d a (j q) S`. If `c q = 0`, every factor of `L'` at `q`
  vanishes, so both sides are zero. Otherwise the images agree by `image_iff`, `S'` is
  transported to representatives of `j q`, `LocalLocus.sum_independent` replaces `S` by them,
  and the two sums agree term by term.
* `match_of_comparison`: let `f : A.Test`, `g : B.Test`, `g' : B'.Test` and suppose the stable
  orbital integrals compare with the same scalars:
  `b'.orbital q.val g' = c q * b.orbital (j q).val g` for every row `q` of `L'`. If `g`
  matches `f` for `B`, that is `∀ q : L.regular, b.orbital q.val g = (matching d a b R).row q f`,
  then `g'` matches `f` for `B'` with any representatives `R'`. The proof rewrites both rows by
  `LocalLocus.row_eq_sum` and applies `sum_comparison`.

## On the archimedean product

For `A B B' : InfiniteData F`, loci `L w`, `L' w` at each archimedean place `w`, and local
data `d w`, `d' w`, `j w`, `c w` satisfying `hΔ` at every place:

* `regularMap j`: the product of the local row maps, a map from the joint rows of `L'` to
  those of `L`. `localRow_regularMap` gives its components.
* `scalar c q`: the product over `w` of the local scalars at the components of `q`.
* `factor_comparison`: the product factor of `d'` at `q` is `scalar c q` times the product
  factor of `d` at `regularMap j q`.
* `transportClasses d d' j c hΔ hc R`: when no local scalar vanishes (`hc`), representatives
  for `L'` copied along `j` from representatives `R` for `L`. `transportClasses_reps` says
  they have the same finite sets.
* `row_comparison`: if the representatives satisfy
  `hR : ∀ w q, (R' w q).reps = (R w (j w q)).reps`, then for every joint test `f` the joint row
  of `L'` at `q` is `scalar c q` times the joint row of `L` at `regularMap j q`. The two
  `sources` coincide and the product factors compare by `factor_comparison`.
* `row_comparison_pure`: on pure tensors `A.pure f` the same identity holds for arbitrary
  representatives. Both rows are products of local rows (`row_pure`), which compare by
  `LocalLocus.sum_comparison`.
* `stable_comparison_pure`: local comparisons of stable orbital integrals multiply to the
  comparison of the joint stable integrals of pure tensors (`stable_pure`).
* `match_of_comparison`: on arbitrary joint tests, with representatives as in `hR` and joint
  stable integrals comparing by `scalar c` along `regularMap j`, a joint match for `B` gives a
  joint match for `B'`.
* `match_pure_of_comparison`: from local matches for `B` and local comparisons of stable
  orbital integrals at every archimedean place, the pure tensor of the local tests for `B'`
  matches `A.pure f` for any representatives. It applies `matches_pure` to the local
  `match_of_comparison`.

On arbitrary joint tests the representatives are tied by `hR`. This file does not prove
that the joint row is independent of the representatives on joint tests that are not pure.
