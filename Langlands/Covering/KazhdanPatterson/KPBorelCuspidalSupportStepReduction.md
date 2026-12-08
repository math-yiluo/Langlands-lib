# Detection by cuspidal components on Kazhdan–Patterson covers, from its induction step

Module `Langlands.Covering.KazhdanPatterson.KPBorelCuspidalSupportStepReduction`, namespace
`Langlands.KazhdanPatterson`.

The module states the induction step of Mœglin–Waldspurger's Proposition I.3.4 (*Spectral
decomposition and Eisenstein series*, Cambridge University Press, 1995, §I.3.4, pp. 45–46) for
smooth metaplectic forms on the adelic cover of a Kazhdan–Patterson cocycle datum, as the
proposition `KPBlockConstantTermCuspidalStepStatement`, and proves

`kpBorelCuspidalSupportDetection_of_step :
KPBlockConstantTermCuspidalStepStatement.{u, w} → KPBorelCuspidalSupportDetectionStatement.{u, w}`.

The step statement is defined in this module and is not proved in it.

## Setting

The data are those of `KPBorelCuspidalSupportDetectionStatement` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction`): a number field `K`
with compact adele quotient, `n` with `NeZero n`, a rank `r`, a finite commutative group `A` killed
by `n` (`hA`), a Kazhdan–Patterson restricted-product cocycle datum `D` with topological local
extensions, the eventual openness `hOpen` of the lifted levels, the local homeomorphism property
`hπ` of the local projections, a lift `σ : GL_r(K) →* E` of the rational points over
`kpNumberFieldAdelicProjection D` (`hσ`), and a character `ε : A →* ℂˣ`. Here
`E = D.cocycle.Extension` carries the topology `D.adelicTopology`, and
`U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` lifts the unipotent radicals of the
standard maximal block parabolic subgroups.

For a block shape `P : BlockShape r`, `blockConstantTerm U P φ` (module
`Langlands.Covering.GenuineBlockConstantTerm`) is the constant term of `φ` along the standard block
parabolic subgroup of shape `P`, written as the iterated averages of `φ` along the lifted radicals
of the maximal shapes `(a, r - a)` for the interior boundaries `a` of `P`. A block shape `Q` with
`P.cuts ⊂ Q.cuts` (strict inclusion of the sets of cuts) is a standard parabolic subgroup strictly
contained in that of `P`. `KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P φ` is the vanishing
of the cuspidal component of `φ` along `P`, tested against pseudo-Eisenstein series of cuspidal
test functions along `P`.

## The statement `KPBlockConstantTermCuspidalStepStatement`

For all the data above, every `φ : E → ℂ` and every block shape `P`:

- if `φ` is a smooth metaplectic form (`IsKPSmoothMetaplecticForm D σ ε φ`),
- `P ≠ BlockShape.singletons r` (the shape is not the Borel shape),
- `blockConstantTerm U Q φ = 0` for every block shape `Q` with `P.cuts ⊂ Q.cuts`, and
- `KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P φ`,

then `blockConstantTerm U P φ = 0`.

For `r > 1` the shape `P` with no cuts (the group itself) is included in the step; there
`blockConstantTerm U P φ = φ` (`blockConstantTerm_of_cuts_eq_empty`). In ranks `r = 0` and `r = 1`
every cut set is a subset of the empty type `Fin (r - 1)`, so the shape without cuts coincides with
`BlockShape.singletons r` and the step says nothing about it; the reduction below then uses the
hypothesis on the Borel constant term instead.

### Origin

Mœglin–Waldspurger prove I.3.4 by induction on the semisimple rank. For a proper standard
parabolic subgroup `P`, the constant term `φ_P` satisfies the hypotheses on the Levi subgroup
`M_P`, since the cuspidal components of `φ` and of `φ_P` along a parabolic subgroup contained in
`P` coincide, and the induction hypothesis gives `φ_P = 0`. The remaining case is the group itself:
when all proper constant terms of `φ` vanish and the cuspidal component of `φ` along `G` vanishes,
then `φ = 0`. For this case the proof first smooths `φ`: it convolves `φ` with a smooth, compactly
supported, `K`-finite kernel `h`. The function `φ′ = δ(h)φ` again has vanishing proper constant
terms, and the corollary of I.2.12 shows that it is rapidly decreasing. The proof then averages `φ′`
against a compactly supported factor along the split centre `A_G`, and density in the cuspidal
subspace `L²₀(A_G G(k)\G)` gives a cuspidal datum whose pairing with it is non-zero when `φ ≠ 0`.
The adjoint convolution moves the smoothing `δ(h)` onto the test function, which yields a non-zero
pairing of `φ` itself with a cuspidal test. This contradicts the vanishing of the cuspidal component
along `G`.

Unrolling the induction, this is the step stated here for `φ_P` on `M_P`: if the constant terms of
`φ` along all standard parabolic subgroups strictly contained in `P` vanish, then `φ_P` is
cuspidal on `M_P`, and the vanishing of the cuspidal component of `φ` along `P` (which is that of
`φ_P` along `P`) forces `φ_P = 0`. The statement here concerns smooth metaplectic forms, which are
continuous, so the conclusion holds everywhere and not only almost everywhere.

## The proof of `kpBorelCuspidalSupportDetection_of_step`

Let `φ` be a smooth metaplectic form with `borelConstantTerm U φ = 0` whose cuspidal components
along all shapes `P ≠ BlockShape.singletons r` vanish.

1. By strong induction on `m`, for every block shape `P` with `P.cutsᶜ.card = m`, the constant term
   `blockConstantTerm U P φ` vanishes. If `P` is the Borel shape, `blockConstantTerm_singletons`
   identifies its constant term with `borelConstantTerm U φ = 0`. Otherwise the step applies: for
   `Q` with `P.cuts ⊂ Q.cuts`, the complements satisfy `Q.cutsᶜ ⊂ P.cutsᶜ`
   (`Finset.compl_ssubset_compl`), so `Q.cutsᶜ.card < m` and the induction hypothesis gives
   `blockConstantTerm U Q φ = 0`; the cuspidal component along `P` vanishes by hypothesis.
2. The shape `P₀ = (BlockShape.cutEquiv r).symm ∅` has no cuts (`BlockShape.cuts_cutEquiv_symm`),
   so `φ = blockConstantTerm U P₀ φ = 0` by `blockConstantTerm_of_cuts_eq_empty`.
