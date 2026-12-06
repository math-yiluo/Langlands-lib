# A split push-out kills the symbol to the powers `Q(α^∨)`

The module `Langlands.Covering.BrylinskiDeligne.PushoutSplittingSymbolProof` proves
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.PushoutSplittingSymbolStatement`, stated in
the module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverSymplectic`.

## The statement

Let `k` be a field, `G` a split connected reductive group over `k` with split pinning `p`,
simply connected derived cover `C → D → G` with compatible pinning `q`, Chevalley data `CD`
and `M`, Weyl-invariant quadratic form `Q` and bisector datum `δ`, and let
`S : SteinbergTorusCover q M δ E` be a central extension of `G(k)` by `K₂(k)`. For a Steinberg
symbol `s : SteinbergSymbol k A` with values in a commutative group `A`, the push-out of `S`
along `MilnorK2.lift s : K₂(k) → A` is the extension `SplitK2CoverPushout.extension S s` of
`G(k)` by `A`. The statement says: if this extension has a homomorphic section
`σ : G(k) →* SplitK2CoverPushout.Cover S s`, then `s(a, b)^{Q(α^∨)} = 1` for every root `α` of
`C`, with `α^∨` the coroot of `G` matched with `α` by `q.indexEquiv`, and all `a`, `b` in `kˣ`.
Nothing is assumed of the field, of the symbol, of the groups or of the quadratic form.

## Declarations

* `exists_kubotaSection_of_pushoutSection`: let `t` be a Steinberg symbol with values in `A`
  and `f : KubotaCover t →* SplitK2CoverPushout.Cover S s` a homomorphism lying over a
  homomorphism `φ : SL(2, k) →* G(k)` (that is, `rightHom (f x) = φ (projection x)`) and equal
  to the identity on `A` (`f (inl a) = inl a`). If the push-out has a homomorphic section `σ`,
  Kubota's cover `KubotaCover t` of `SL(2, k)` has a homomorphic section of its projection.
* `pushoutSplittingSymbol_of_kubotaSplitIff`: `PushoutSplittingSymbolStatement` follows from
  `KubotaCoverSplitIffStatement` and `RootKubotaPushoutStatement`.
* `pushoutSplittingSymbol`: the theorem whose type is exactly
  `PushoutSplittingSymbolStatement`, universe-polymorphic in the universes `u` of the field,
  `v` of the cover `E` and `w` of `A`. It applies `pushoutSplittingSymbol_of_kubotaSplitIff` to
  the Library's proofs `kubotaCoverSplitIff` of
  `KubotaCoverSplitIffStatement` (module `KubotaCoverSplitIffProof`) and
  `rootKubotaPushout` of `RootKubotaPushoutStatement` (module
  `SplitK2CoverRootRestrictionPushoutProof`).

## The proof

Fix a section `σ`, a root `α` and `a`, `b` in `kˣ`. Write `φ = rootSL2Hom q M α` for the
homomorphism `SL(2, k) → G(k)` of the root `α` and `s' = rootKubotaPushoutSymbol Q α s`, the
symbol `(a, b) ↦ s(a, b)^{−Q(α^∨)}` (`rootKubotaPushoutSymbol_apply`). The proved
`RootKubotaPushoutStatement` gives a homomorphism
`f : KubotaCover s' →* SplitK2CoverPushout.Cover S s` lying over `φ` and equal to the identity
on `A`; its values at the unitriangular sections are not used.

**A section of Kubota's cover** (`exists_kubotaSection_of_pushoutSection`). The two
homomorphisms `f` and `σ ∘ φ ∘ projection` from Kubota's cover to the push-out agree on the
subgroup `H` (`MonoidHom.eqLocus`) of the `x` with `f x = σ (φ (projection x))`. The projection
restricted to `H` is bijective onto `SL(2, k)`:

* *injective*: an element `x` of `H` over `1` has `x.right = 1`, so `x = inl x.left`, and then
  `inl x.left = f (inl x.left) = σ (φ 1) = 1` in the push-out; since `inl` of the extension is
  injective, `x.left = 1` and `x = 1`;
* *surjective*: for `g` in `SL(2, k)`, `f (sectionMap g) · σ (φ g)⁻¹` lies over
  `φ g · (φ g)⁻¹ = 1`, so by exactness of the push-out extension
  (`range_inl_eq_ker_rightHom`) it equals `inl a` for some `a ∈ A`; then
  `f (inl a⁻¹ · sectionMap g) = (inl a)⁻¹ · f (sectionMap g) = σ (φ g)`, so
  `inl a⁻¹ · sectionMap g` lies in `H` over `g`.

The inverse of the resulting isomorphism `H ≃* SL(2, k)` (`MulEquiv.ofBijective`), followed by
the inclusion of `H`, is a homomorphic section of the projection of `KubotaCover s'`. The
argument uses neither centrality of `A` nor any property of `f` beyond the two displayed ones.

**Conclusion** (`pushoutSplittingSymbol_of_kubotaSplitIff`). By `KubotaCoverSplitIffStatement`
for the field `k`, the group `A` and the symbol `s'`, a homomorphic section of Kubota's cover
exists only if `s'(a, b) = 1` for all `a`, `b`. Hence `s(a, b)^{−Q(α^∨)} = 1`, and taking
inverses (`zpow_neg`, `inv_eq_one`) gives `s(a, b)^{Q(α^∨)} = 1`.

## Relation to the sources

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by K₂*, Publ. Math.
IHÉS 94 (2001), §11.1, printed pp. 72–73 (PDF pp. 68–69): for `SL(2)` with the extension
defined by `Q`, the cocycle of the torus is `c(α^∨(a), α^∨(b)) = Q(α^∨){a, b}` ((11.1.4)–(11.1.5)).
This is the computation behind `RootKubotaPushoutStatement`, which supplies a homomorphism
from Kubota's cover for `s(a, b)^{−Q(α^∨)}` to the push-out, lying over the root homomorphism
from `SL₂`. The sign comes from the convention for Kubota's factor set in the Library.

T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc. Japan 19 (1967),
§3, printed pp. 119–120 (PDF pp. 6–7), proves nontriviality of the Hilbert-symbol factor set
over local fields. The Library's `KubotaCoverSplitIffStatement` gives the splitting criterion
over an arbitrary field. A homomorphic section exists exactly when the Steinberg symbol is
trivial.

The equalizer argument above gives the reduction from the push-out to the cover of `SL₂` at a
root.
