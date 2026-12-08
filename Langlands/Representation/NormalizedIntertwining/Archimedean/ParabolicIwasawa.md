# Haar measure of `GL_N(F)` in parabolic Iwasawa coordinates

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.ParabolicIwasawa`.

The field `F` carries its Borel σ-algebra; each result below states its hypotheses on the
measures `μT` on `Fˣ` and `μ` on `F`.

- `compactHaar n`: the Haar probability measure on `K = unitaryCompact F n`, left and right
  invariant.
- `borelHaar μT μ n`: the image of `μT^n ⊗ μ^{n(n-1)/2} ⊗ compactHaar n` under
  `(d, x, k) ↦ diag(d) n(x) k`, defined for arbitrary measures `μT` and `μ`. For `μT` σ-finite
  Haar and `μ` additive Haar it is a Haar measure of `GL_n(F)` (the instance after the
  definition), since it is a positive multiple of a Haar measure
  (`LeviBlockIwasawa.exists_haar_eq_map_borel`). The Haar hypotheses matter: in dimension
  `n = 1`, taking `μT = 0` gives the zero measure. (In dimension zero all coordinate products are
  empty and the measure has mass one for any `μT`, `μ`.)
- `lintegral_pi_borelHaar`: for `μT` σ-finite Haar and `μ` additive Haar, the integral of a
  measurable `h ≥ 0` for the product of the measures `borelHaar μT μ` of the blocks of a shape
  `A` is the iterated integral over `μT^N`, over `μ` on the block unipotent entries and over the
  product of the measures `compactHaar` of the blocks: the Levi formula of `LeviBlockIwasawa`
  with constant one.
- `orderedBlockScale_of_unitary`, `lintegral_leviCompact_mul`,
  `lintegral_leviCompact_conj_radical`: a block diagonal element of `K` scales nothing:
  its `orderedBlockScale` is one, left translation by it preserves `compactHaar N`, and, for `μ`
  additive Haar, conjugation by it preserves the product measure `μ^{dim}` on the radical
  coordinates of a measurable `φ ≥ 0` (`LeviConjugationScaling.lintegral_conjPatternPoint` with
  unitary blocks, whose determinants have norm one).
- `exists_lintegral_parabolic` (**main result**): for a Haar measure `μG` on `GL_N(F)`, a
  σ-finite Haar measure `μT` on `Fˣ` and an additive Haar measure `μ` on `F`, there is `c > 0`
  such that for every block shape `A` and measurable `f ≥ 0`
  `∫ f dμG = c ∫_M ∫_x ∫_K f(ι_A(m) u_A(x) k)`, with the product of the measures `borelHaar μT μ`
  of the blocks on `M`, `μ` on each radical coordinate and `compactHaar N` on `K`. It follows from
  `BorelBlockIwasawa.exists_lintegral_eq_borel_blocks` and the Levi formula by
  `StageIwasawa.lintegral_levi_stage`; the constant is that of the Borel formula and does not
  depend on `A`.
