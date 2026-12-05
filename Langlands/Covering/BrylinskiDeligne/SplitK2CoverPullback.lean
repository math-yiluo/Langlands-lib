import Langlands.Covering.BrylinskiDeligne.SplitK2CoverUniquenessStatement
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.TorusCoverMaps
import Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof

/-! # Pull-back of a cover by `K₂` along a root-compatible homomorphism

Let `G'` and `G` be split reductive groups over a field `k` with pinnings `p'`, `p`, simply
connected derived covers with based pinnings `q'`, `q` and Chevalley models `M'`, `M`, and let
`S : SteinbergTorusCover q M δ E` be a central extension of `G(k)` by `K₂(k)` in the sense of
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`, for a bisector datum `δ = (D, η)`.

* `RootCompatibleHom q' q M' M`: a homomorphism `φ : G' → G` of group schemes with a
  homomorphism `e : Y' → Y` of the cocharacter lattices of the pinned tori and a homomorphism
  `St' → St` of the full Steinberg groups of the covers, compatible with the maps to `G'(k)` and
  `G(k)`, sending each simple torus word `h_{α'}(x)` to the torus word `h_α(x)` of a simple root
  `α` with `e(α'^∨) = α^∨`, and intertwining the actions of the tori. The identity of `G` is
  such a homomorphism (`RootCompatibleHom.id`).
* `bisectorCoverMap e hD`: when `D(e y, e z) = D'(y, z)`, the homomorphism `E_{D'} → E_D` of
  bisector covers of the tori over `T'(k) → T(k)`, the identity on `K₂(k)`. It sends the lift
  `({η'(α'^∨), x}, α'^∨(x))` to `({η(α^∨), x}, α^∨(x))` when `e(α'^∨) = α^∨` and
  `η'(α'^∨) = η(α^∨)` (`bisectorCoverMap_torusCorootLift`).
* `SteinbergTorusCover.pullback`: the pull-back of `E` along `φ(k) : G'(k) → G(k)` is a cover
  `SteinbergTorusCover q' M' δ'` for every bisector datum `δ' = (D', η')` with
  `D' = D ∘ (e × e)` and `η'(α'^∨) = η(α^∨)` on the simple coroots (Gan–Gao §5.5 for Levi
  subgroups).
* `SteinbergTorusCover.nonempty_pullbackEquiv`, `SteinbergTorusCover.exists_pullbackHom`: given
  the uniqueness proposition `SteinbergTorusCoverUniqueStatement`, every cover `S'` of `G'(k)`
  for `δ'` is equivalent, as an extension of `G'(k)` by `K₂(k)`, to the pull-back of `E`, and
  there is a homomorphism `E' → E` over `φ(k)` that is the identity on `K₂(k)` and matches the
  generators.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

attribute [local instance] TorusSymbol.coefficientAction

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {k : Type u} [Field k]

/-! ### Torus words in the group -/

section TorusWord

variable {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h)
  {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base} (M : CD.toChevalleyData.ChevGroup k)

/-- Rational points are functorial: mapping along `f` and then `g` is mapping along `f ≫ g`. -/
private theorem map_points_comp' {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of k))}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (x : rationalPoints G₁) :
    rationalPoints.map g (rationalPoints.map f x) = rationalPoints.map (f ≫ g) x := by
  simp only [rationalPoints.map_apply, Category.assoc, Grp.comp_hom_hom]

omit [IsAffineHom C.X.hom] in
/-- The two routes from the preimage of `T` in `C` to `G(k)`, through `T(k)` and through `C(k)`,
agree. -/
private theorem torusMap_scToTorus'
    (s : rationalPoints (CommGroupScheme.toGrp
      (AlgebraicFundamentalGroup.Choice.scTorus (p.derivedCoverChoice d π h)))) :
    torusMap (p.derivedCoverChoice d π h)
        (SplitCoverCorootComparison.scToTorus (p := p) (h := h) s) =
      derivedMap (p.derivedCoverChoice d π h)
        (SplitCoverCorootComparison.scInclusion (p := p) (h := h) s) := by
  change rationalPoints.map p.inclusion (SplitCoverCorootComparison.scToTorus (p := p) (h := h) s) =
    rationalPoints.map (π ≫ d) (SplitCoverCorootComparison.scInclusion (p := p) (h := h) s)
  simp only [SplitCoverCorootComparison.scToTorus, SplitCoverCorootComparison.scInclusion,
    map_points_comp']
  exact congrArg (fun f => rationalPoints.map f s) (subgroupIntersection_condition
    (π ≫ d) p.inclusion).symm

/-- The image in `G(k)` of the torus word `h_α(x)` of a simple root `α` of the cover is the value
`α^∨(x)` in `T(k)` of the matched simple coroot of `G`. -/
theorem derivedMap_pinnedFullSteinbergProjection_torusWord (i : q.pinning.base.support)
    (x : kˣ) :
    derivedMap (p.derivedCoverChoice d π h) (pinnedFullSteinbergProjection q.pinning M
        (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) x)) =
      torusMap (p.derivedCoverChoice d π h)
        (TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i)) x) := by
  rw [← SplitCoverCorootComparison.scToTorus_scCoroot, torusMap_scToTorus',
    SplitCoverCorootComparison.scInclusion_scCoroot, pinnedFullSteinbergProjection_torusWord]
  simp only [SplitPinning.simpleCorootPoint, MonoidHom.comp_apply, rationalPoints.map_apply,
    MulEquiv.coe_toMonoidHom, SplitPinning.corootHom_hom_hom, Category.assoc]

/-- Every point of `G(k)` is the image of an element of the full Steinberg group of the cover
times the image of a point of the torus. -/
theorem exists_projection_mul_torusMap (x : rationalPoints G) :
    ∃ (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo))
      (t : rationalPoints p.torus.toGrp),
      derivedMap (p.derivedCoverChoice d π h) (pinnedFullSteinbergProjection q.pinning M g) *
        torusMap (p.derivedCoverChoice d π h) t = x := by
  obtain ⟨c, t, hct⟩ := SplitReductiveCoverAssembly.exists_derived_mul_torus
    (p.derivedCoverChoice d π h) p.isSplitTorus x
  have hC : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
  obtain ⟨g, rfl⟩ := pinnedFullSteinbergProjection_surjective q M
    (pinnedFullSteinbergPresentation k C q.pinning hC M).2 c
  exact ⟨g, t, hct⟩

end TorusWord

/-! ### Root-compatible homomorphisms -/

section Hom

variable {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π}
  {G' D' C' : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G'.X.hom]
  [IsAffineHom C'.X.hom] {p' : SplitPinning G'} {d' : D' ⟶ G'} {π' : C' ⟶ D'}
  {h' : IsSimplyConnectedDerivedCover d' π'}

/-- A homomorphism `φ : G' → G` of split reductive groups compatible with the pinned data of the
simply connected derived covers: a homomorphism `e : Y' → Y` of the cocharacter lattices of the
pinned tori with `φ(y(x)) = (e y)(x)` on `T'(k)`, and a homomorphism `St' → St` of the full
Steinberg groups of the Chevalley models `M'`, `M` of the covers lying over `φ(k)`, which sends
the torus word `h_{α'}(x)` of each simple root `α'` of the cover of `G'` to the torus word
`h_α(x)` of a simple root `α` of the cover of `G` with `e(α'^∨) = α^∨` (on the matched simple
coroots of `G'` and `G`), and intertwines the action of `t ∈ T'(k)` with the action of its image
in `T(k)`. -/
structure RootCompatibleHom (q' : p'.DerivedCoverPinning d' π' h')
    (q : p.DerivedCoverPinning d π h)
    {CD' : ChevalleyLieData q'.pinning.rootDatum q'.pinning.base}
    {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    (M' : CD'.toChevalleyData.ChevGroup k) (M : CD.toChevalleyData.ChevGroup k) where
  /-- The homomorphism `φ : G' → G` of group schemes. -/
  hom : G' ⟶ G
  /-- The homomorphism `e : Y' → Y` of the cocharacter lattices of the pinned tori. -/
  cocharacterMap : cocharacterLattice p'.torus →ₗ[ℤ] cocharacterLattice p.torus
  map_torusMap (t : rationalPoints p'.torus.toGrp) :
    rationalPoints.map hom (torusMap (p'.derivedCoverChoice d' π' h') t) =
      torusMap (p.derivedCoverChoice d π h)
        (TorusSymbol.pointMap (MonoidHom.id kˣ) cocharacterMap p'.isSplitTorus t)
  /-- The homomorphism `St' → St` of the full Steinberg groups of the covers. -/
  steinbergHom : FullSteinbergGroup k (chevalleySteinbergData CD' .atLeastTwo) →*
    FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)
  map_derivedMap (g : FullSteinbergGroup k (chevalleySteinbergData CD' .atLeastTwo)) :
    rationalPoints.map hom (derivedMap (p'.derivedCoverChoice d' π' h')
        (pinnedFullSteinbergProjection q'.pinning M' g)) =
      derivedMap (p.derivedCoverChoice d π h)
        (pinnedFullSteinbergProjection q.pinning M (steinbergHom g))
  /-- The simple root `α` of the cover of `G` attached to a simple root `α'` of the cover of
  `G'`. -/
  simpleMap : q'.pinning.base.support → q.pinning.base.support
  steinbergHom_torusWord (i : q'.pinning.base.support) (x : kˣ) :
    steinbergHom (FullSteinbergGroup.torusWord _ (i : q'.pinning.rootIndex) x) =
      FullSteinbergGroup.torusWord _ (simpleMap i : q.pinning.rootIndex) x
  cocharacterMap_coroot (i : q'.pinning.base.support) :
    cocharacterMap (p'.rootDatum.coroot (q'.simpleEquiv i)) =
      p.rootDatum.coroot (q.simpleEquiv (simpleMap i))
  steinbergHom_torusAction (t : rationalPoints p'.torus.toGrp)
      (g : FullSteinbergGroup k (chevalleySteinbergData CD' .atLeastTwo)) :
    steinbergHom (ambientFullSteinbergTorusAction q' t g) =
      ambientFullSteinbergTorusAction q
        (TorusSymbol.pointMap (MonoidHom.id kˣ) cocharacterMap p'.isSplitTorus t)
        (steinbergHom g)

/-- The map of torus points induced by the identity of the cocharacter lattice is the
identity. -/
theorem pointMap_id {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) (t : rationalPoints T.toGrp) :
    TorusSymbol.pointMap (MonoidHom.id kˣ) LinearMap.id hT t = t := by
  have hm : TorusSymbol.pointMap (MonoidHom.id kˣ) LinearMap.id hT = MonoidHom.id _ :=
    MonoidHom.eq_of_eqOn_dense (TorusSymbol.closure_cocharacterPoint_eq_top hT) (by
      rintro _ ⟨y, a, rfl⟩
      rw [TorusSymbol.pointMap_cocharacterPoint]
      rfl)
  exact DFunLike.congr_fun hm t

/-- The identity of `G` is a root-compatible homomorphism. -/
def RootCompatibleHom.id (q : p.DerivedCoverPinning d π h)
    {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    (M : CD.toChevalleyData.ChevGroup k) : RootCompatibleHom q q M M where
  hom := 𝟙 G
  cocharacterMap := LinearMap.id
  map_torusMap t := by
    rw [pointMap_id]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  steinbergHom := MonoidHom.id _
  map_derivedMap g := by
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, MonoidHom.id_apply]
  simpleMap := _root_.id
  steinbergHom_torusWord _ _ := rfl
  cocharacterMap_coroot _ := rfl
  steinbergHom_torusAction t g := by
    rw [pointMap_id]
    rfl

end Hom

/-! ### Maps of bisector covers -/

section BisectorMap

variable {G G' : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [IsAffineHom G'.X.hom] {p : SplitPinning G} {p' : SplitPinning G'}
  {Q : WeylInvariantQuadraticForm p} {Q' : WeylInvariantQuadraticForm p'}
  {δ : BisectorDatum p Q} {δ' : BisectorDatum p' Q'}
  (e : cocharacterLattice p'.torus →ₗ[ℤ] cocharacterLattice p.torus)
  (hD : ∀ y z, δ.bisector.form (e y) (e z) = δ'.bisector.form y z)

/-- For a homomorphism `e : Y' → Y` of cocharacter lattices of split tori carrying the bisector
`D` of `δ` to the bisector `D'` of `δ'`, the homomorphism of bisector covers `E_{D'} → E_D`
sending `(b, t)` to `(b, e(t))`, where `e(t)` is the induced map `T'(k) → T(k)`. -/
def bisectorCoverMap :
    TorusK2Cover.Extension p'.isSplitTorus δ'.bisector →*
      TorusK2Cover.Extension p.isSplitTorus δ.bisector :=
  TorusSymbol.extensionMap (MonoidHom.id kˣ) e p'.isSplitTorus p.isSplitTorus
    δ'.bisector.form (MilnorK2.symbol k).toPairing δ.bisector.form (MilnorK2.symbol k).toPairing
    (MonoidHom.id (MilnorK2 k)) hD fun _ _ => rfl

/-- The map of bisector covers is the identity on `K₂(k)`. -/
@[simp] theorem bisectorCoverMap_inl (b : MilnorK2 k) :
    bisectorCoverMap e hD ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).inl b) =
      (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).inl b :=
  TorusSymbol.extensionMap_inclusion _ _ _ _ _ _ _ _ _ _ _ b

/-- The map of bisector covers lies over the map `T'(k) → T(k)` induced by `e`. -/
theorem rightHom_bisectorCoverMap (x : TorusK2Cover.Extension p'.isSplitTorus δ'.bisector) :
    (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom (bisectorCoverMap e hD x) =
      TorusSymbol.pointMap (MonoidHom.id kˣ) e p'.isSplitTorus
        ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom x) :=
  rfl

/-- If `e` sends the simple coroot `α'^∨` to the simple coroot `α^∨` and `η'(α'^∨) = η(α^∨)`,
the map of bisector covers sends the lift `({η'(α'^∨), x}, α'^∨(x))` of `δ'` to the lift
`({η(α^∨), x}, α^∨(x))` of `δ`. -/
theorem bisectorCoverMap_torusCorootLift (i' : p'.base.support) (i : p.base.support)
    (hi : e (p'.rootDatum.coroot i') = p.rootDatum.coroot i)
    (hη : δ'.eta (Multiplicative.ofAdd (simpleCorootBasis p' i')) =
      δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))) (x : kˣ) :
    bisectorCoverMap e hD (δ'.torusCorootLift i' x) = δ.torusCorootLift i x := by
  apply Langlands.NormalizedTwoCocycle.Extension.ext
  · refine (TorusSymbol.extensionMap_left (MonoidHom.id kˣ) e p'.isSplitTorus p.isSplitTorus
      δ'.bisector.form (MilnorK2.symbol k).toPairing δ.bisector.form (MilnorK2.symbol k).toPairing
      (MonoidHom.id (MilnorK2 k)) hD (fun _ _ => rfl) (δ'.torusCorootLift i' x)).trans ?_
    change MilnorK2.symbol k (δ'.eta (Multiplicative.ofAdd (simpleCorootBasis p' i'))) x =
      MilnorK2.symbol k (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i))) x
    rw [hη]
  · change TorusSymbol.pointMap (MonoidHom.id kˣ) e p'.isSplitTorus
        (TorusSymbol.cocharacterPoint (p'.rootDatum.coroot i') x) =
      TorusSymbol.cocharacterPoint (p.rootDatum.coroot i) x
    rw [TorusSymbol.pointMap_cocharacterPoint, hi]
    rfl

end BisectorMap

/-! ### The pull-back of a cover -/

namespace SteinbergTorusCover

variable {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π} {q : p.DerivedCoverPinning d π h}
  {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base} {M : CD.toChevalleyData.ChevGroup k}
  {Q : WeylInvariantQuadraticForm p} {δ : BisectorDatum p Q}
  {G' D' C' : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G'.X.hom]
  [IsAffineHom C'.X.hom] {p' : SplitPinning G'} {d' : D' ⟶ G'} {π' : C' ⟶ D'}
  {h' : IsSimplyConnectedDerivedCover d' π'} {q' : p'.DerivedCoverPinning d' π' h'}
  {CD' : ChevalleyLieData q'.pinning.rootDatum q'.pinning.base}
  {M' : CD'.toChevalleyData.ChevGroup k}
  {Q' : WeylInvariantQuadraticForm p'} {δ' : BisectorDatum p' Q'}
  {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E) (Φ : RootCompatibleHom q' q M' M)
  (hD : ∀ y z, δ.bisector.form (Φ.cocharacterMap y) (Φ.cocharacterMap z) =
    δ'.bisector.form y z)
  (hη : ∀ i : q'.pinning.base.support,
    δ'.eta (Multiplicative.ofAdd (simpleCorootBasis p' (q'.simpleEquiv i))) =
      δ.eta (Multiplicative.ofAdd (simpleCorootBasis p (q.simpleEquiv (Φ.simpleMap i)))))

/-- The group of the pull-back: pairs `(x, g')` of `x ∈ E` and `g' ∈ G'(k)` with the same image
in `G(k)`. -/
abbrev PullbackGroup := Pullback S.extension.rightHom (rationalPoints.map Φ.hom)

/-- The map from the full Steinberg group of the cover of `G'` to the pull-back,
`g' ↦ (S(Φ(g')), image of g' in G'(k))`, where `Φ` is the supplied map of full Steinberg
groups. -/
def pullbackSteinbergHom :
    FullSteinbergGroup k (chevalleySteinbergData CD' .atLeastTwo) →* S.PullbackGroup Φ :=
  pullbackLift _ _ (S.steinbergHom.comp Φ.steinbergHom)
    ((derivedMap (p'.derivedCoverChoice d' π' h')).comp (pinnedFullSteinbergProjection q'.pinning M'))
    (MonoidHom.ext fun g => by
      change S.extension.rightHom (S.steinbergHom (Φ.steinbergHom g)) =
        rationalPoints.map Φ.hom (derivedMap (p'.derivedCoverChoice d' π' h')
          (pinnedFullSteinbergProjection q'.pinning M' g))
      rw [S.rightHom_steinbergHom, Φ.map_derivedMap])

/-- The map from the bisector cover of `T'(k)` to the pull-back,
`e' ↦ (S(bisectorCoverMap e'), image of e' in G'(k))`. -/
def pullbackTorusHom :
    TorusK2Cover.Extension p'.isSplitTorus δ'.bisector →* S.PullbackGroup Φ :=
  pullbackLift _ _ (S.torusHom.comp (bisectorCoverMap Φ.cocharacterMap hD))
    ((torusMap (p'.derivedCoverChoice d' π' h')).comp
      (TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom)
    (MonoidHom.ext fun x => by
      change S.extension.rightHom (S.torusHom (bisectorCoverMap Φ.cocharacterMap hD x)) =
        rationalPoints.map Φ.hom (torusMap (p'.derivedCoverChoice d' π' h')
          ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom x))
      rw [S.rightHom_torusHom, rightHom_bisectorCoverMap, Φ.map_torusMap])

theorem pullbackTorusHom_inl (b : MilnorK2 k) :
    S.pullbackTorusHom Φ hD ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).inl b) =
      (pullbackExtension S.extension (rationalPoints.map Φ.hom)).inl b := by
  apply Subtype.ext
  apply Prod.ext
  · change S.torusHom (bisectorCoverMap Φ.cocharacterMap hD
        ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).inl b)) = S.extension.inl b
    rw [bisectorCoverMap_inl, S.torusHom_inl]
  · change torusMap (p'.derivedCoverChoice d' π' h')
        ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom
          ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).inl b)) = 1
    rw [GroupExtension.rightHom_inl, map_one]

/-- **The pull-back of a cover along a root-compatible homomorphism.** For a cover `S` of
`G(k)` for the bisector datum `δ = (D, η)` and a root-compatible homomorphism `φ : G' → G` with
lattice map `e`, the pull-back of the extension `S` along `φ(k) : G'(k) → G(k)` is a cover of
`G'(k)` for every bisector datum `δ' = (D', η')` with `D'(y, z) = D(e y, e z)` and
`η'(α'^∨) = η(α^∨)` on the simple coroots, where `α` is the simple root attached to `α'`. The
map from the full Steinberg group of the cover of `G'` is `g' ↦ (S(Φ(g')), ḡ')`, where `Φ` is the
supplied map of full Steinberg groups and `ḡ'` is the image of `g'` in `G'(k)`, and the map from
the bisector cover of `T'(k)` is `e' ↦ (S(bisectorCoverMap e'), ē')`, where `ē'` is the image of
`e'` in `G'(k)`. -/
def pullback : SteinbergTorusCover q' M' δ' (S.PullbackGroup Φ) where
  extension := pullbackExtension S.extension (rationalPoints.map Φ.hom)
  central := pullbackExtension_central _ _ S.central
  steinbergHom := S.pullbackSteinbergHom Φ
  rightHom_steinbergHom _ := rfl
  torusHom := S.pullbackTorusHom Φ hD
  rightHom_torusHom _ := rfl
  torusHom_inl := S.pullbackTorusHom_inl Φ hD
  steinbergHom_torusWord i x := by
    apply Subtype.ext
    apply Prod.ext
    · change S.steinbergHom (Φ.steinbergHom
          (FullSteinbergGroup.torusWord _ (i : q'.pinning.rootIndex) x)) =
        S.torusHom (bisectorCoverMap Φ.cocharacterMap hD (δ'.torusCorootLift (q'.simpleEquiv i) x))
      rw [Φ.steinbergHom_torusWord, S.steinbergHom_torusWord,
        bisectorCoverMap_torusCorootLift Φ.cocharacterMap hD (q'.simpleEquiv i)
          (q.simpleEquiv (Φ.simpleMap i)) (Φ.cocharacterMap_coroot i) (hη i)]
    · change derivedMap (p'.derivedCoverChoice d' π' h') (pinnedFullSteinbergProjection q'.pinning M'
          (FullSteinbergGroup.torusWord _ (i : q'.pinning.rootIndex) x)) =
        torusMap (p'.derivedCoverChoice d' π' h')
          ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom
            (δ'.torusCorootLift (q'.simpleEquiv i) x))
      rw [BisectorDatum.rightHom_torusCorootLift,
        derivedMap_pinnedFullSteinbergProjection_torusWord]
  conj_steinbergHom e g := by
    apply Subtype.ext
    apply Prod.ext
    · change S.torusHom (bisectorCoverMap Φ.cocharacterMap hD e) *
          S.steinbergHom (Φ.steinbergHom g) *
          (S.torusHom (bisectorCoverMap Φ.cocharacterMap hD e))⁻¹ =
        S.steinbergHom (Φ.steinbergHom (ambientFullSteinbergTorusAction q'
          ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom e) g))
      rw [S.conj_steinbergHom, Φ.steinbergHom_torusAction, rightHom_bisectorCoverMap]
    · change torusMap (p'.derivedCoverChoice d' π' h')
          ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom e) *
          derivedMap (p'.derivedCoverChoice d' π' h') (pinnedFullSteinbergProjection q'.pinning M' g) *
          (torusMap (p'.derivedCoverChoice d' π' h')
            ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom e))⁻¹ =
        derivedMap (p'.derivedCoverChoice d' π' h') (pinnedFullSteinbergProjection q'.pinning M'
          (ambientFullSteinbergTorusAction q'
            ((TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom e) g))
      exact (FullKernelData.derivedMap_torusAction SplitPinning.derivedCoverRootEquivariance _
        g).symm
  generated x := by
    obtain ⟨g, t, hgt⟩ := exists_projection_mul_torusMap q' M' x.1.2
    obtain ⟨e, rfl⟩ :=
      (TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).rightHom_surjective t
    set y := S.pullbackSteinbergHom Φ g * S.pullbackTorusHom Φ hD e with hy
    have hker : y⁻¹ * x ∈ (pullbackExtension S.extension (rationalPoints.map Φ.hom)).inl.range := by
      rw [GroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        inv_mul_eq_one]
      exact hgt
    obtain ⟨b, hb⟩ := hker
    refine ⟨g, e * (TorusK2Cover.groupExtension p'.isSplitTorus δ'.bisector).inl b, ?_⟩
    rw [map_mul, S.pullbackTorusHom_inl, hb, ← mul_assoc, ← hy, mul_inv_cancel_left]

@[simp] theorem pullback_steinbergHom_fst
    (g : FullSteinbergGroup k (chevalleySteinbergData CD' .atLeastTwo)) :
    pullbackFst _ _ ((S.pullback Φ hD hη).steinbergHom g) = S.steinbergHom (Φ.steinbergHom g) :=
  rfl

@[simp] theorem pullback_torusHom_fst (e : TorusK2Cover.Extension p'.isSplitTorus δ'.bisector) :
    pullbackFst _ _ ((S.pullback Φ hD hη).torusHom e) =
      S.torusHom (bisectorCoverMap Φ.cocharacterMap hD e) :=
  rfl

/-! ### Comparison with a given cover of `G'(k)` -/

variable {E' : Type w} [Group E'] (S' : SteinbergTorusCover q' M' δ' E')

include hD hη in
/-- **The pull-back is the cover of `G'(k)`.** Given the uniqueness proposition, every cover
`S'` of `G'(k)` for `δ'` is equivalent, as an extension of `G'(k)` by `K₂(k)`, to the pull-back
of `S` along `φ(k)`. -/
theorem nonempty_pullbackEquiv
    (huniq : SteinbergTorusCoverUniqueStatement.{u, w, max u v}) :
    Nonempty (S'.extension.Equiv (pullbackExtension S.extension (rationalPoints.map Φ.hom))) := by
  obtain ⟨f, hs, ht⟩ := huniq q' M' δ' S' (S.pullback Φ hD hη)
  exact ⟨{ toMulEquiv := f,
            inl_comm := funext fun b => S'.apply_inl_of_compat (S.pullback Φ hD hη)
              (f := f.toMonoidHom) ht b,
            rightHom_comm := funext fun x => S'.rightHom_apply_of_compat (S.pullback Φ hD hη)
              (f := f.toMonoidHom) hs ht x }⟩

include hη in
/-- **The homomorphism from a cover of `G'(k)` to the cover of `G(k)`.** Given the uniqueness
proposition, for every cover `S'` of `G'(k)` for `δ'` there is a homomorphism `E' → E` lying
over `φ(k) : G'(k) → G(k)`, equal to the identity on `K₂(k)`, sending the image of `g'` in the
full Steinberg group of the cover of `G'` to the image of its image in the full Steinberg group
of the cover of `G`, and the image of `e'` in the bisector cover of `T'(k)` to the image of its
image in the bisector cover of `T(k)`. By `SteinbergTorusCover.hom_ext` it is unique. -/
theorem exists_pullbackHom (huniq : SteinbergTorusCoverUniqueStatement.{u, w, max u v}) :
    ∃ f : E' →* E,
      (∀ x, S.extension.rightHom (f x) = rationalPoints.map Φ.hom (S'.extension.rightHom x)) ∧
      (∀ b, f (S'.extension.inl b) = S.extension.inl b) ∧
      (∀ g, f (S'.steinbergHom g) = S.steinbergHom (Φ.steinbergHom g)) ∧
      ∀ e, f (S'.torusHom e) = S.torusHom (bisectorCoverMap Φ.cocharacterMap hD e) := by
  obtain ⟨f, hs, ht⟩ := huniq q' M' δ' S' (S.pullback Φ hD hη)
  refine ⟨(pullbackFst _ _).comp f.toMonoidHom, fun x => ?_, fun b => ?_, fun g => ?_,
    fun e => ?_⟩
  · have hx := (f x).property
    change S.extension.rightHom (f x).1.1 = rationalPoints.map Φ.hom (f x).1.2 at hx
    change S.extension.rightHom (f x).1.1 = _
    rw [hx]
    congr 1
    exact S'.rightHom_apply_of_compat (S.pullback Φ hD hη) (f := f.toMonoidHom) hs ht x
  · change pullbackFst _ _ (f (S'.extension.inl b)) = _
    rw [show f (S'.extension.inl b) = (S.pullback Φ hD hη).extension.inl b from
      S'.apply_inl_of_compat (S.pullback Φ hD hη) (f := f.toMonoidHom) ht b]
    rfl
  · change pullbackFst _ _ (f (S'.steinbergHom g)) = _
    rw [hs]
    rfl
  · change pullbackFst _ _ (f (S'.torusHom e)) = _
    rw [ht]
    rfl

end SteinbergTorusCover

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
