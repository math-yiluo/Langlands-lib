# Push-outs of a split K₂ cover along a symbol when Q(α^∨) = 1

The module `Langlands.Covering.BrylinskiDeligne.PushoutSplitIffOfCorootValueOneProof`
proves the theorem
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.pushoutSplitIffOfCorootValueOne`.
Its type is the proposition
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.PushoutSplitIffOfCorootValueOneStatement`
of the module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverSymplectic`, for
all universe levels `u` (of the field), `v` (of the cover `E`) and `w` (of the
coefficient group `A`). The theorem adds no hypothesis. The field, the split pinning
with its simply connected derived cover data, the Chevalley data, the Weyl-invariant
quadratic form, the bisector datum, the cover, the commutative group `A` and the
Steinberg symbol are all arbitrary.

## The statement

Let `k` be a field and `G` a split reductive group over `k` with split pinning `p`,
with simply connected derived cover data `d`, `π`, `h`, `q`, Chevalley data `CD`, `M`,
a Weyl-invariant integral quadratic form `Q` on the cocharacter lattice and a
bisector datum `δ` of `Q`. Let `S : SteinbergTorusCover q M δ E` be a central
extension `E` of `G(k)` by `K₂(k)` presented by the Steinberg group and the torus
cover (module `Langlands.Covering.BrylinskiDeligne.SplitK2Cover`), and let `s` be a
Steinberg symbol of `k` with values in a commutative group `A`. Write
`SplitK2CoverPushout.extension S s` for the push-out of `E` along
`MilnorK2.lift s : K₂(k) → A`. This is a central extension of `G(k)` by `A`, from the
module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverPushout`.

Suppose some root `α` of the pinning of the derived cover satisfies
`Q(α^∨) = 1`, where `α^∨ = p.rootDatum.coroot (q.indexEquiv α)` is the matching coroot
of `G`. The statement then says the following. There is a homomorphism
`σ : G(k) →* SplitK2CoverPushout.Cover S s` with
`(SplitK2CoverPushout.extension S s).rightHom (σ g) = g` for every `g` exactly when
`s(a, b) = 1` for all `a`, `b` in `kˣ`.

## The proof

Besides the theorem, the module declares two public theorems for the converse
direction.

1. `SplitK2Cover.milnorK2Lift_eq_one_of_symbol_trivial`: if `s(a, b) = 1` for all `a`,
   `b`, then `MilnorK2.lift s` is the trivial homomorphism. Two homomorphisms out of
   `K₂(k)` that agree on all symbols `{a, b}` are equal (`MilnorK2.hom_ext` of the module
   `Langlands.KTheory.MilnorK2Laws`), and `MilnorK2.lift s {a, b} = s(a, b) = 1`
   (`MilnorK2.lift_symbol` of the module `Langlands.KTheory.MilnorK2`).
2. `SplitK2Cover.pushout_exists_section_of_symbol_trivial`: if `s` is trivial, the
   push-out has a homomorphic section. Let `f = SplitK2CoverPushout.fromCover S s` be the
   map `E → Cover S s`. On `K₂(k)` it is `MilnorK2.lift s` followed by the inclusion of
   `A` (`SplitK2CoverPushout.fromCover_inl`), so by step 1 it is trivial on `K₂(k)`.
   The image of `K₂(k)` is the kernel of `E → G(k)` (`range_inl_eq_ker_rightHom` of the
   group extension `S.extension`). The projection `E → G(k)` is surjective, so `f` factors
   through it (`MonoidHom.liftOfSurjective`): there is `σ : G(k) →* Cover S s` with
   `σ(x̄) = f(x)` for every `x ∈ E` with image `x̄`. Write `g = x̄`. Then the push-out
   projection sends `σ(g) = f(x)` to the image of `x` in `G(k)`
   (`SplitK2CoverPushout.rightHom_fromCover`), which is `g`.
3. The theorem `pushoutSplitIffOfCorootValueOne`. Take the root `α` with `Q(α^∨) = 1`.
   For the forward direction, let `σ` be a homomorphic section. The theorem
   `SplitK2Cover.pushoutSplittingSymbol` of the module
   `Langlands.Covering.BrylinskiDeligne.PushoutSplittingSymbolProof` proves
   `PushoutSplittingSymbolStatement`, so it gives `s(a, b)^{Q(α^∨)} = 1` for all `a`, `b`. Since `Q(α^∨) = 1`, this power is
   `s(a, b)` (`zpow_one`). The converse direction is step 2.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Mathematical origin

Brylinski and Deligne compute the restriction of a central extension of a split
simply connected group by `K₂` to the `SL(2)` of a root. Steinberg's cocycle on the
torus is then `c(α^∨(a), α^∨(b)) = Q(α^∨){a, b}`. This is (11.1.4)–(11.1.5) in §11.1 of
J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by K₂*,
Publ. Math. IHÉS 94 (2001), printed pp. 72–73 (PDF pp. 68–69), registered as
`brylinski-deligne-2001-central-extensions`. After push-out along `s`, the
restriction to that `SL(2)` is a Kubota cover. Its symbol is
`(a, b) ↦ s(a, b)^{±Q(α^∨)}`, where the sign depends on the cocycle convention. A
homomorphic section of the push-out therefore forces `s(a, b)^{Q(α^∨)} = 1`. This is
the content of `PushoutSplittingSymbolStatement`. When `Q(α^∨) = 1` it gives `s = 1`.
The converse direction holds for every push-out of a central extension along the
trivial homomorphism. Such a push-out splits because the map from the original
extension kills the kernel. This argument is elementary and follows no particular
source.

The case `Q(α^∨) = 1` is the normalization of the symplectic group used by
W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), registered as
`gan-gao-2018-langlands-weissman-program`. In §16.1.2, printed p. 265 (PDF p. 283),
`Sp₂ᵣ` carries the Weyl-invariant form with value `1` at the short simple coroot,
which is the coroot of the long simple root. In §16.3, printed p. 268 (PDF p. 286),
the same normalization `Q(α_r^∨) = 1` gives, for `n = 2`, the cover that Gan and Gao
relate to the classical metaplectic double cover. The module proves only the
algebraic splitting criterion stated above. It does not formalize the comparison with
the metaplectic group.
