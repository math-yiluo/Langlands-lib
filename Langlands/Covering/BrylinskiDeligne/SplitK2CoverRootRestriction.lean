import Langlands.Covering.BrylinskiDeligne.SplitK2CoverWeylLifts
import Langlands.Covering.BrylinskiDeligne.KubotaCover

/-! # Restriction of a cover by `K₂` to the `SL₂` of a root

Let `S : SteinbergTorusCover q M δ E` be a central extension of `G(k)` by `K₂(k)` as in
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`, where `C` is the simply connected cover of
the derived group of `G`, `M` a Chevalley model of its pinning and `Q` the Weyl-invariant
quadratic form. For a root `α` of `C`:

* `milnorSymbolZPow k m`: the Steinberg symbol `(a, b) ↦ {a, b}^m` with values in `K₂(k)`.
* `rootSL2Hom q M α`: the homomorphism `SL(2, k) → G(k)` of the root `α`, the rank-one
  homomorphism `M.rootRankOne α` of the Chevalley model followed by the pinned isomorphism onto
  `C` and the map `C(k) → G(k)`. It sends the upper and lower unitriangular matrices to the
  images of the root generators of `α` and `−α` (`rootSL2Hom_upper`, `rootSL2Hom_lower`).
* `rootKubotaSymbol Q α = milnorSymbolZPow k (−Q(α^∨))`: Kubota's cover for this symbol has
  torus defect `{a, b}^{Q(α^∨)}` (`kubotaSteinbergLift_torusDefect_rootKubotaSymbol`).
* `RootKubotaRestrictionStatement` (stated, not proved here): there is a homomorphism from
  Kubota's cover `KubotaCover (rootKubotaSymbol Q α)` to `E` lying over `rootSL2Hom q M α`,
  equal to the identity on `K₂(k)` and sending the sections at the upper and lower
  unitriangular matrices to the root lifts `x̃_α(t)` and `x̃_{−α}(t)`. In other words the
  pullback of `E` along `rootSL2Hom q M α` is isomorphic to Kubota's cover of `SL(2, k)` for
  `{a, b}^{−Q(α^∨)}` (Brylinski–Deligne §11.1, (11.1.4)–(11.1.5)).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

attribute [local instance] Langlands.trivialCoefficientAction

/-- The Steinberg symbol `(a, b) ↦ {a, b}^m` with values in Milnor's `K₂(k)`. -/
def milnorSymbolZPow (k : Type u) [Field k] (m : ℤ) : SteinbergSymbol k (MilnorK2 k) where
  toFun a b := MilnorK2.symbol k a b ^ m
  map_mul_left' a₁ a₂ b := by rw [(MilnorK2.symbol k).map_mul_left, mul_zpow]
  map_mul_right' a b₁ b₂ := by rw [(MilnorK2.symbol k).map_mul_right, mul_zpow]
  steinberg' a b hab := by rw [(MilnorK2.symbol k).steinberg a b hab, one_zpow]

@[simp] theorem milnorSymbolZPow_apply (k : Type u) [Field k] (m : ℤ) (a b : kˣ) :
    milnorSymbolZPow k m a b = MilnorK2.symbol k a b ^ m :=
  rfl

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

section RootHom

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h) {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k)

private local instance : IsAffineHom M.H.X.hom := M.affine
private local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
private local instance : Smooth M.H.X.hom := M.smooth

/-- The homomorphism `SL(2, k) → G(k)` of a root `α` of the simply connected cover `C`: the
rank-one homomorphism of the Chevalley model at `α`, the pinned isomorphism from the Chevalley
model onto `C`, and the map `C(k) → G(k)`. -/
def rootSL2Hom (α : q.pinning.rootIndex) : SL(2, k) →* rationalPoints G :=
  (derivedMap (p.derivedCoverChoice d π h)).comp
    ((rationalPoints.map (q.pinning.chevalleyIso M).groupIso.hom).comp (M.rootRankOne α))

/-- The upper unitriangular matrix of parameter `t` goes to the image of `x_α(t)`. -/
theorem rootSL2Hom_upper (α : q.pinning.rootIndex) (t : k) :
    rootSL2Hom q M α (SplitExistence.sl2Upper t) =
      derivedMap (p.derivedCoverChoice d π h)
        (pinnedFullSteinbergProjection q.pinning M (FullSteinbergGroup.rootGenerator _ α t)) := by
  rw [pinnedFullSteinbergProjection_rootGenerator, pinnedSteinbergRoot]
  exact congrArg (fun x => derivedMap (p.derivedCoverChoice d π h)
    (rationalPoints.map (q.pinning.chevalleyIso M).groupIso.hom x)) (M.rootRankOne_upper α t)

/-- The lower unitriangular matrix of parameter `t` goes to the image of `x_{−α}(t)`. -/
theorem rootSL2Hom_lower (α : q.pinning.rootIndex) (t : k) :
    rootSL2Hom q M α (SplitExistence.sl2Lower t) =
      derivedMap (p.derivedCoverChoice d π h)
        (pinnedFullSteinbergProjection q.pinning M
          (FullSteinbergGroup.rootGenerator _
            ((chevalleySteinbergData CD .atLeastTwo).opposite α) t)) := by
  rw [pinnedFullSteinbergProjection_rootGenerator, pinnedSteinbergRoot]
  exact congrArg (fun x => derivedMap (p.derivedCoverChoice d π h)
    (rationalPoints.map (q.pinning.chevalleyIso M).groupIso.hom x)) (M.rootRankOne_lower α t)

variable {q}

/-- The symbol `(a, b) ↦ {a, b}^{−Q(α^∨)}` of a root `α` of `C`, where `α^∨` is the coroot of the
matched root of `G`. Kubota's cover for this symbol has torus defect `{a, b}^{Q(α^∨)}`. -/
def rootKubotaSymbol (Q : WeylInvariantQuadraticForm p) (α : q.pinning.rootIndex) :
    SteinbergSymbol k (MilnorK2 k) :=
  milnorSymbolZPow k (-Q.form (p.rootDatum.coroot (q.indexEquiv α)))

/-- In Kubota's cover for `rootKubotaSymbol Q α`, the torus defect `h(a) h(b) h(ab)⁻¹` of the
Steinberg group of `SL₂` lifts to `{a, b}^{Q(α^∨)}`. -/
theorem kubotaSteinbergLift_torusDefect_rootKubotaSymbol (Q : WeylInvariantQuadraticForm p)
    (α : q.pinning.rootIndex) (a b : kˣ) :
    kubotaSteinbergLift (rootKubotaSymbol Q α)
        (SteinbergGroup.torusDefect (Langlands.KazhdanPatterson.typeASteinbergData 1)
          (Langlands.KazhdanPatterson.TypeARoot.simple (m := 1) 0) a b) =
      inl (kubotaCocycle (rootKubotaSymbol Q α))
        (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))) := by
  rw [kubotaSteinbergLift_torusDefect, rootKubotaSymbol, milnorSymbolZPow_apply, zpow_neg,
    inv_inv]

end RootHom

/-- **Restriction to the `SL₂` of a root** (Brylinski–Deligne §11.1, (11.1.4)–(11.1.5)). For
every field `k`, every split pinning of a connected reductive group `G` over `k` with simply
connected derived cover `C` and compatible pinning `q`, every Chevalley model `M`, every
Weyl-invariant quadratic form `Q` with bisector datum `δ`, every cover
`S : SteinbergTorusCover q M δ E` of `G(k)` by `K₂(k)` and every root `α` of `C`, there is a
homomorphism `f` from Kubota's cover of `SL(2, k)` for the symbol `{a, b}^{−Q(α^∨)}` to `E` such
that `f` lies over `rootSL2Hom q M α`, is the identity on `K₂(k)`, and sends the sections at the
upper and lower unitriangular matrices of parameter `t` to the root lifts `x̃_α(t)` and
`x̃_{−α}(t)`. -/
def RootKubotaRestrictionStatement : Prop :=
  ∀ {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
    (α : q.pinning.rootIndex),
    ∃ f : KubotaCover (rootKubotaSymbol Q α) →* E,
      (∀ x, S.extension.rightHom (f x) =
        rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaSymbol Q α)) x)) ∧
      (∀ b, f (inl (kubotaCocycle (rootKubotaSymbol Q α)) b) = S.extension.inl b) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaSymbol Q α)) (SplitExistence.sl2Upper t)) =
        S.rootLift α t) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaSymbol Q α)) (SplitExistence.sl2Lower t)) =
        S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) t)

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
