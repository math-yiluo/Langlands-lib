# The split part of a centralizer torus after field extension

Let `G` be a group scheme over a field `k`, let `S` be a split torus over `k`,
and let `t : T → G` be a homomorphism from a commutative group scheme `T`
through which `S` factors as `s ≫ t`. Assume that `t` represents the whole
centralizer of `s ≫ t`, in the sense of `SubgroupFunctor.IsRepresentedBy`. Let
`ℓ/k` be a field extension, and let `a : A → T ×ₖ ℓ` be a largest split
subtorus of the base change of `T` (`IsLargestSplitSubtorus`).

## Results

* `IsLargestSplitSubtorus.torusCentralizer_baseChange_le`: the centralizer of
  `a ≫ t_ℓ` in `G ×ₖ ℓ` is contained in the image of `t_ℓ`, the base change
  of `t`. The base change of `S` is a split torus mapping to `T ×ₖ ℓ`, so it
  factors through `a`. A point centralizing `A` therefore centralizes the base
  change of `S`. By `torusCentralizer_baseChange`, the centralizer of the base
  change of `S` is the base change of the centralizer of `S`, which `t_ℓ`
  represents.
* `IsLargestSplitSubtorus.isMaximalSplitTorus_baseChange`: if `t` is a closed
  subgroup, then `a ≫ t_ℓ` is a maximal split torus of `G ×ₖ ℓ`. A largest
  split subtorus is maximal split in `T ×ₖ ℓ`, and by the first result every
  split torus of `G ×ₖ ℓ` containing `A` lies in `T ×ₖ ℓ`.
* `IsLargestSplitSubtorus.torusCentralizer_baseChange_isRepresentedBy`: the
  base change `t_ℓ` represents the centralizer of `a ≫ t_ℓ`. One inclusion is
  the first result, and the other holds because `T ×ₖ ℓ` is commutative and
  contains `A`.
* `TorusCentralizerTorusData.ofLargestSplitBaseChange`: when `T` is a torus
  and `t` is a closed subgroup, this packages the base change of `T` with the
  base change of `t` as `TorusCentralizerTorusData (a ≫ t_ℓ)`. Its torus and
  inclusion are literally the base changes of `T` and `t`.

The hypotheses do not require `S` to be a maximal split torus of `G`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §7.9.2, opens with a
quasi-split group `G` over `k`, a finite extension `ℓ/k` and a maximally split
maximal torus `T` of `G`, and states that `T ×ₖ ℓ` is a maximally split
maximal torus of `G ×ₖ ℓ`. For a quasi-split group, the centralizer of a
maximal split torus `S` is such a torus `T`. The results above give this
statement in the form used by the Library: the largest split subtorus of
`T ×ₖ ℓ` is a maximal split torus of `G ×ₖ ℓ`, and its centralizer is
`T ×ₖ ℓ`.
