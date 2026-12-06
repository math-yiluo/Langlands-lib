import Langlands.Covering.BrylinskiDeligne.KubotaCoverSplitIffProof
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushoutProof

/-! # A split push-out kills the symbol to the powers `Q(α^∨)`

Proof of `PushoutSplittingSymbolStatement`. Let `σ` be a homomorphic section of the push-out
`SplitK2CoverPushout.extension S s` of `G(k)` by `A`, and let `α` be a root. Put
`s' = rootKubotaPushoutSymbol Q α s`, so `s'(a, b) = s(a, b)^{−Q(α^∨)}`, and let
`f : KubotaCover s' → SplitK2CoverPushout.Cover S s` be the homomorphism of
`RootKubotaPushoutStatement`, lying over `φ = rootSL2Hom q M α` and equal to the identity on `A`.

* `exists_kubotaSection_of_pushoutSection`: the elements `x` of Kubota's cover with
  `f x = σ (φ (projection x))` form a subgroup `H` (the equalizer of two homomorphisms) which the
  projection maps bijectively onto `SL(2, k)`. Injectivity: an element of `H` over `1` is
  `inl a`, and then `inl a = f (inl a) = σ (φ 1) = 1` in the push-out, so `a = 1`.
  Surjectivity: for `g` in `SL(2, k)`, `f (sectionMap g) · σ (φ g)⁻¹` lies over `1`, hence is
  `inl a` for some `a ∈ A`, and `inl a⁻¹ · sectionMap g` lies in `H` over `g`. The inverse of
  this isomorphism is a homomorphic section of Kubota's cover.
* `pushoutSplittingSymbol_of_kubotaSplitIff`: then `KubotaCoverSplitIffStatement` gives
  `s'(a, b) = 1`, that is `s(a, b)^{−Q(α^∨)} = 1`, hence `s(a, b)^{Q(α^∨)} = 1`.
* `pushoutSplittingSymbol`: the statement itself, from `kubotaCoverSplitIff`
  and `rootKubotaPushout`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

attribute [local instance] Langlands.trivialCoefficientAction

section Section

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] {S : SteinbergTorusCover q M δ E}
  {A : Type w} [CommGroup A] {s : SteinbergSymbol k A}

/-- **Pulling a section back to Kubota's cover.** Let `t` be a Steinberg symbol and
`f : KubotaCover t →* SplitK2CoverPushout.Cover S s` a homomorphism lying over a homomorphism
`φ : SL(2, k) →* G(k)` and equal to the identity on `A`. If the push-out has a homomorphic
section `σ`, then Kubota's cover for `t` has one: the inverse of the projection restricted to
the subgroup of the `x` with `f x = σ (φ (projection x))`. -/
theorem exists_kubotaSection_of_pushoutSection (t : SteinbergSymbol k A)
    (φ : SL(2, k) →* rationalPoints G) (f : KubotaCover t →* SplitK2CoverPushout.Cover S s)
    (hf : ∀ x, (SplitK2CoverPushout.extension S s).rightHom (f x) =
      φ (projection (kubotaCocycle t) x))
    (hfinl : ∀ a, f (inl (kubotaCocycle t) a) = (SplitK2CoverPushout.extension S s).inl a)
    (σ : rationalPoints G →* SplitK2CoverPushout.Cover S s)
    (hσ : ∀ g, (SplitK2CoverPushout.extension S s).rightHom (σ g) = g) :
    ∃ τ : SL(2, k) →* KubotaCover t, ∀ g, projection (kubotaCocycle t) (τ g) = g := by
  let c := kubotaCocycle t
  let ext := SplitK2CoverPushout.extension S s
  change ∀ x, ext.rightHom (f x) = φ (projection c x) at hf
  change ∀ a, f (inl c a) = ext.inl a at hfinl
  change ∀ g, ext.rightHom (σ g) = g at hσ
  change ∃ τ : SL(2, k) →* c.Extension, ∀ g, projection c (τ g) = g
  let H : Subgroup (KubotaCover t) := MonoidHom.eqLocus f (σ.comp (φ.comp (projection c)))
  have hH (x : KubotaCover t) : x ∈ H ↔ f x = σ (φ (projection c x)) := Iff.rfl
  let ρ : H →* SL(2, k) := (projection c).comp H.subtype
  have hinj : Function.Injective ρ := by
    refine (injective_iff_map_eq_one ρ).mpr ?_
    rintro ⟨x, hx⟩ hρ
    have hr : x.right = 1 := hρ
    have hx' : x = inl c x.left := NormalizedTwoCocycle.Extension.ext rfl hr
    have h1 : ext.inl x.left = 1 := by
      rw [← hfinl, ← hx', (hH x).mp hx, projection_apply, hr, map_one, map_one]
    have hl : x.left = 1 := (map_eq_one_iff _ ext.inl_injective).mp h1
    apply Subtype.ext
    show x = 1
    rw [hx', hl, map_one]
  have hsurj : Function.Surjective ρ := by
    intro g
    have hker : f (sectionMap c g) * (σ (φ g))⁻¹ ∈ ext.inl.range := by
      rw [ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hf,
        projection_sectionMap, hσ, mul_inv_cancel]
    obtain ⟨a, ha⟩ := hker
    have hproj : projection c (inl c a⁻¹ * sectionMap c g) = g := by
      rw [map_mul, projection_inl, projection_sectionMap, one_mul]
    have hfx : f (inl c a⁻¹ * sectionMap c g) = σ (φ g) := by
      rw [map_mul, hfinl, map_inv, ha, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact ⟨⟨inl c a⁻¹ * sectionMap c g, (hH _).mpr (by rw [hfx, hproj])⟩, hproj⟩
  let e : H ≃* SL(2, k) := MulEquiv.ofBijective ρ ⟨hinj, hsurj⟩
  exact ⟨H.subtype.comp e.symm.toMonoidHom, fun g => e.apply_symm_apply g⟩

end Section

/-- **`PushoutSplittingSymbolStatement` from Kubota's splitting criterion and the restriction to
the `SL₂` of a root.** Given a homomorphic section of the push-out and a root `α`, Kubota's
cover for `s(a, b)^{−Q(α^∨)}` has a homomorphic section
(`exists_kubotaSection_of_pushoutSection` applied to the homomorphism of
`RootKubotaPushoutStatement`), so `KubotaCoverSplitIffStatement` gives
`s(a, b)^{−Q(α^∨)} = 1`. -/
theorem pushoutSplittingSymbol_of_kubotaSplitIff (hK : KubotaCoverSplitIffStatement.{u, w})
    (hR : RootKubotaPushoutStatement.{u, v, w}) : PushoutSplittingSymbolStatement.{u, v, w} := by
  intro k _ G D C _ _ p d π h q CD M Q δ E _ S A _ s σ hσ α a b
  obtain ⟨f, hf, hfinl, -, -⟩ := hR S s α
  have hτ := exists_kubotaSection_of_pushoutSection (rootKubotaPushoutSymbol Q α s)
    (rootSL2Hom q M α) f hf hfinl σ hσ
  have h1 := (hK k A (rootKubotaPushoutSymbol Q α s)).mp hτ a b
  rwa [rootKubotaPushoutSymbol_apply, zpow_neg, inv_eq_one] at h1

/-- **A split push-out kills `s` to the powers `Q(α^∨)`.** If the push-out of a
Brylinski–Deligne cover along a Steinberg symbol `s` has a homomorphic section, then
`s(a, b)^{Q(α^∨)} = 1` for every root `α` and all `a, b ∈ kˣ`. -/
theorem pushoutSplittingSymbol : PushoutSplittingSymbolStatement.{u, v, w} :=
  pushoutSplittingSymbol_of_kubotaSplitIff kubotaCoverSplitIff
    rootKubotaPushout

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
