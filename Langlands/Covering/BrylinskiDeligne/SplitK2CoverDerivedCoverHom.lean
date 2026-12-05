import Langlands.Covering.BrylinskiDeligne.SplitK2CoverPullback
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergFactorKernel

/-! # Root-compatible homomorphisms from homomorphisms of the simply connected covers

Let `G'` and `G` be split reductive groups over a field `k` with pinnings `p'`, `p`, simply
connected derived covers `C' → D' → G'` and `C → D → G` with based pinnings `q'`, `q`, and
Chevalley models `M'`, `M` with full Steinberg groups `St'`, `St`.

* `DerivedCoverHom q' q M' M`: a homomorphism `φ : G' → G` with a homomorphism `e : Y' → Y` of
  the cocharacter lattices of the pinned tori compatible with `φ` on `T'(k)`, and a
  homomorphism `ψ : C' → C` over `φ` that carries the coroot of each root `a` of `C'` to the
  coroot of a root `ι(a)` of `C` and the signed root point `x_a(t)` to `x_{ι(a)}(c_a t)` for a
  unit `c_a`, with `ι(-a) = -ι(a)` and `c_{-a} = c_a⁻¹`, sending simple roots to simple roots
  with `c = 1` there, and compatible with the roots of `G'` and `G` on `T'(k)`.
* `DerivedCoverHom.steinbergHom`: when `St' → C'(k)` and `St → C(k)` are universal central
  extensions, the homomorphism `St' → St` over `ψ(k) : C'(k) → C(k)` given by universality.
  When moreover `k` has a unit `v` with `v² ≠ 1`, `steinbergHom_rootGenerator` shows that it
  sends `x_a(z)` to `x_{ι(a)}(c_a z)`.
* `DerivedCoverHom.toRootCompatibleHom`: under the same hypotheses, the root-compatible
  homomorphism of `Langlands.Covering.BrylinskiDeligne.SplitK2CoverPullback` with this map of
  Steinberg groups, so that `SteinbergTorusCover.pullback` applies to it.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverSteinbergRootData SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {k : Type u} [Field k]

section DerivedCoverHom

variable {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π}
  {G' D' C' : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G'.X.hom]
  [IsAffineHom C'.X.hom] {p' : SplitPinning G'} {d' : D' ⟶ G'} {π' : C' ⟶ D'}
  {h' : IsSimplyConnectedDerivedCover d' π'}

/-- A homomorphism `φ : G' → G` of split reductive groups together with a homomorphism
`ψ : C' → C` of the simply connected derived covers over it, compatible with the pinned data:
a homomorphism `e : Y' → Y` of the cocharacter lattices of the pinned tori with
`φ(t) = e_*(t)` on `T'(k)`; a map `ι` of the roots of `C'` to the roots of `C` and units `c_a`
such that `ψ` carries the coroot of `a` to the coroot of `ι(a)` and the signed root point
`x_a(t)` to `x_{ι(a)}(c_a t)`, with `ι(-a) = -ι(a)` and `c_{-a} = c_a⁻¹`; a map `σ` of the
simple roots with `ι = σ` and `c = 1` on them and `e(α'^∨) = σ(α')^∨` on the matched simple
coroots of `G'` and `G`; and, for every root `a` of `C'`, the matched root of `G` at `ι(a)`
composed with `e_*` equals the matched root of `G'` at `a` on `T'(k)`. -/
structure DerivedCoverHom (q' : p'.DerivedCoverPinning d' π' h')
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
  /-- The homomorphism `ψ : C' → C` of the simply connected covers. -/
  coverHom : C' ⟶ C
  map_derivedMap (c : rationalPoints C') :
    rationalPoints.map hom (derivedMap (p'.derivedCoverChoice d' π' h') c) =
      derivedMap (p.derivedCoverChoice d π h) (rationalPoints.map coverHom c)
  /-- The root `ι(a)` of `C` attached to a root `a` of `C'`. -/
  rootMap : q'.pinning.rootIndex → q.pinning.rootIndex
  /-- The unit `c_a` by which `ψ` rescales the signed root points of `a`. -/
  rootScale : q'.pinning.rootIndex → kˣ
  corootHom_comp (a : q'.pinning.rootIndex) :
    q'.pinning.corootHom a ≫ coverHom = q.pinning.corootHom (rootMap a)
  map_root (a : q'.pinning.rootIndex) (t : k) :
    rationalPoints.map coverHom (pinnedSteinbergRoot q'.pinning M' a t) =
      pinnedSteinbergRoot q.pinning M (rootMap a) (rootScale a * t)
  rootMap_neg (a : q'.pinning.rootIndex) :
    rootMap (negIndex q'.pinning.rootDatum a) = negIndex q.pinning.rootDatum (rootMap a)
  rootScale_neg (a : q'.pinning.rootIndex) :
    rootScale (negIndex q'.pinning.rootDatum a) = (rootScale a)⁻¹
  /-- The simple root `σ(α')` of `C` attached to a simple root `α'` of `C'`. -/
  simpleMap : q'.pinning.base.support → q.pinning.base.support
  rootMap_simple (i : q'.pinning.base.support) :
    rootMap (i : q'.pinning.rootIndex) = (simpleMap i : q.pinning.rootIndex)
  rootScale_simple (i : q'.pinning.base.support) : rootScale (i : q'.pinning.rootIndex) = 1
  cocharacterMap_coroot (i : q'.pinning.base.support) :
    cocharacterMap (p'.rootDatum.coroot (q'.simpleEquiv i)) =
      p.rootDatum.coroot (q.simpleEquiv (simpleMap i))
  charEval_ambientRoot (a : q'.pinning.rootIndex) (t : rationalPoints p'.torus.toGrp) :
    p.charEval (ambientRoot q (rootMap a))
        (TorusSymbol.pointMap (MonoidHom.id kˣ) cocharacterMap p'.isSplitTorus t) =
      p'.charEval (ambientRoot q' a) t

/-- The identity of `G` and of `C` is a homomorphism of the simply connected covers compatible
with the pinned data, with `ι` and `σ` the identities and all `c_a = 1`. -/
def DerivedCoverHom.id (q : p.DerivedCoverPinning d π h)
    {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    (M : CD.toChevalleyData.ChevGroup k) : DerivedCoverHom q q M M where
  hom := 𝟙 G
  cocharacterMap := LinearMap.id
  map_torusMap t := by
    rw [pointMap_id]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  coverHom := 𝟙 C
  map_derivedMap c := by
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  rootMap := _root_.id
  rootScale _ := 1
  corootHom_comp _ := Category.comp_id _
  map_root a t := by
    rw [Units.val_one, one_mul]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rfl
  rootMap_neg _ := rfl
  rootScale_neg _ := inv_one.symm
  simpleMap := _root_.id
  rootMap_simple _ := rfl
  rootScale_simple _ := rfl
  cocharacterMap_coroot _ := rfl
  charEval_ambientRoot a t := by
    rw [pointMap_id]
    rfl

namespace DerivedCoverHom

variable {q' : p'.DerivedCoverPinning d' π' h'} {q : p.DerivedCoverPinning d π h}
  {CD' : ChevalleyLieData q'.pinning.rootDatum q'.pinning.base}
  {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M' : CD'.toChevalleyData.ChevGroup k} {M : CD.toChevalleyData.ChevGroup k}
  (Ψ : DerivedCoverHom q' q M' M)
  (hU' : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection q'.pinning M'))
  (hU : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection q.pinning M))

include hU in
/-- The extension of `C'(k)` obtained by pulling back `St → C(k)` along `ψ(k)`. -/
private theorem isCentralExtension_pullbackSnd :
    IsCentralExtension (pullbackSnd (pinnedFullSteinbergProjection q.pinning M)
      (rationalPoints.map Ψ.coverHom)) :=
  IsCentralExtension.of_groupExtension
    (pullbackExtension hU.isCentralExtension.toGroupExtension (rationalPoints.map Ψ.coverHom))
    (pullbackExtension_central _ _
      hU.isCentralExtension.toGroupExtension_range_inl_le_center)

include hU' hU in
/-- **The homomorphism of full Steinberg groups.** If `St' → C'(k)` and `St → C(k)` are
universal central extensions, the homomorphism `St' → St` lying over `ψ(k) : C'(k) → C(k)`:
the universal lift of `St' → C'(k)` to the pull-back of `St → C(k)` along `ψ(k)`, followed by
the projection to `St`. -/
def steinbergHom :
    FullSteinbergGroup k (chevalleySteinbergData CD' .atLeastTwo) →*
      FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo) :=
  (pullbackFst (pinnedFullSteinbergProjection q.pinning M)
      (rationalPoints.map Ψ.coverHom)).comp
    (hU'.lift _ (Ψ.isCentralExtension_pullbackSnd hU))

/-- The homomorphism of Steinberg groups lies over `ψ(k)`. -/
theorem projection_steinbergHom (g : FullSteinbergGroup k (chevalleySteinbergData CD' .atLeastTwo)) :
    pinnedFullSteinbergProjection q.pinning M (Ψ.steinbergHom hU' hU g) =
      rationalPoints.map Ψ.coverHom (pinnedFullSteinbergProjection q'.pinning M' g) := by
  have h₁ := DFunLike.congr_fun (pullback_condition (pinnedFullSteinbergProjection q.pinning M)
    (rationalPoints.map Ψ.coverHom)) (hU'.lift _ (Ψ.isCentralExtension_pullbackSnd hU) g)
  have h₂ := hU'.lift_apply _ (Ψ.isCentralExtension_pullbackSnd hU) g
  simp only [MonoidHom.coe_comp, Function.comp_apply] at h₁
  rw [h₂] at h₁
  exact h₁

/-- `ψ` carries the image of the torus word `h_a(x)` of `C'` to the image of the torus word
`h_{ι(a)}(x)` of `C`. -/
theorem map_projection_torusWord (a : q'.pinning.rootIndex) (x : kˣ) :
    rationalPoints.map Ψ.coverHom (pinnedFullSteinbergProjection q'.pinning M'
        (FullSteinbergGroup.torusWord _ a x)) =
      pinnedFullSteinbergProjection q.pinning M
        (FullSteinbergGroup.torusWord _ (Ψ.rootMap a) x) := by
  rw [pinnedFullSteinbergProjection_torusWord, pinnedFullSteinbergProjection_torusWord,
    rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Ψ.corootHom_comp]

/-- **Root generators.** If moreover `v² ≠ 1` for a unit `v`, the homomorphism of Steinberg
groups sends `x_a(z)` to `x_{ι(a)}(c_a z)`. Both are commutators `⁅h(v), x(y)⁆` whose entries
have the same images in `C(k)`, by `rootGenerator_eq_commutator`, and commutators in the
central extension `St → C(k)` depend only on these images. -/
theorem steinbergHom_rootGenerator (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (a : q'.pinning.rootIndex) (z : k) :
    Ψ.steinbergHom hU' hU (FullSteinbergGroup.rootGenerator _ a z) =
      FullSteinbergGroup.rootGenerator _ (Ψ.rootMap a) (Ψ.rootScale a * z) := by
  rw [PinnedFullSteinbergFactorKernel.rootGenerator_eq_commutator hU' a v hv z,
    PinnedFullSteinbergFactorKernel.rootGenerator_eq_commutator hU (Ψ.rootMap a) v hv
      (Ψ.rootScale a * z), map_commutatorElement]
  apply hU.isCentralExtension.commutatorElement_eq_of_map_eq
  · rw [projection_steinbergHom, map_projection_torusWord]
  · rw [projection_steinbergHom, pinnedFullSteinbergProjection_rootGenerator,
      pinnedFullSteinbergProjection_rootGenerator, Ψ.map_root, mul_left_comm]

/-- The homomorphism of Steinberg groups sends the torus word `h_α(x)` of a simple root to the
torus word `h_{σ(α)}(x)`. -/
theorem steinbergHom_torusWord (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (i : q'.pinning.base.support) (x : kˣ) :
    Ψ.steinbergHom hU' hU (FullSteinbergGroup.torusWord _ (i : q'.pinning.rootIndex) x) =
      FullSteinbergGroup.torusWord _ (Ψ.simpleMap i : q.pinning.rootIndex) x := by
  have hw (t : kˣ) :
      Ψ.steinbergHom hU' hU (FullSteinbergGroup.weylWord _ (i : q'.pinning.rootIndex) t) =
        FullSteinbergGroup.weylWord _ (Ψ.simpleMap i : q.pinning.rootIndex) t := by
    simp only [FullSteinbergGroup.weylWord, SteinbergPresentationData.weylWord, map_mul,
      chevalleySteinbergData_opposite, Ψ.steinbergHom_rootGenerator hU' hU v hv, Ψ.rootMap_neg,
      Ψ.rootScale_neg, Ψ.rootScale_simple, Ψ.rootMap_simple, inv_one, Units.val_one, one_mul]
  simp only [FullSteinbergGroup.torusWord, SteinbergPresentationData.torusWord, map_mul]
  exact congrArg₂ (· * ·) (hw x) (hw (-1))

/-- The homomorphism of Steinberg groups intertwines the action of `t ∈ T'(k)` on `St'` with the
action of `e_*(t)` on `St`. -/
theorem steinbergHom_torusAction (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (t : rationalPoints p'.torus.toGrp)
    (g : FullSteinbergGroup k (chevalleySteinbergData CD' .atLeastTwo)) :
    Ψ.steinbergHom hU' hU (ambientFullSteinbergTorusAction q' t g) =
      ambientFullSteinbergTorusAction q
        (TorusSymbol.pointMap (MonoidHom.id kˣ) Ψ.cocharacterMap p'.isSplitTorus t)
        (Ψ.steinbergHom hU' hU g) := by
  have hext : (Ψ.steinbergHom hU' hU).comp (ambientFullSteinbergTorusAction q' t).toMonoidHom =
      (ambientFullSteinbergTorusAction q
        (TorusSymbol.pointMap (MonoidHom.id kˣ) Ψ.cocharacterMap p'.isSplitTorus t)).toMonoidHom.comp
        (Ψ.steinbergHom hU' hU) := by
    apply FullSteinbergGroup.hom_ext
    intro a z
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      ambientFullSteinbergTorusAction_rootGenerator, Ψ.steinbergHom_rootGenerator hU' hU v hv,
      Ψ.charEval_ambientRoot]
    rw [mul_left_comm]
  exact DFunLike.congr_fun hext g

/-- **The root-compatible homomorphism.** Under the universality of `St' → C'(k)` and
`St → C(k)` and for a unit `v` with `v² ≠ 1`, a homomorphism of the simply connected covers
over `φ` compatible with the pinned data gives a root-compatible homomorphism, with the
homomorphism of Steinberg groups `steinbergHom`. -/
def toRootCompatibleHom (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) : RootCompatibleHom q' q M' M where
  hom := Ψ.hom
  cocharacterMap := Ψ.cocharacterMap
  map_torusMap := Ψ.map_torusMap
  steinbergHom := Ψ.steinbergHom hU' hU
  map_derivedMap g := by
    rw [Ψ.map_derivedMap, projection_steinbergHom]
  simpleMap := Ψ.simpleMap
  steinbergHom_torusWord := Ψ.steinbergHom_torusWord hU' hU v hv
  cocharacterMap_coroot := Ψ.cocharacterMap_coroot
  steinbergHom_torusAction := Ψ.steinbergHom_torusAction hU' hU v hv

@[simp] theorem toRootCompatibleHom_hom (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) :
    (Ψ.toRootCompatibleHom hU' hU v hv).hom = Ψ.hom :=
  rfl

@[simp] theorem toRootCompatibleHom_steinbergHom (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) :
    (Ψ.toRootCompatibleHom hU' hU v hv).steinbergHom = Ψ.steinbergHom hU' hU :=
  rfl

end DerivedCoverHom

end DerivedCoverHom

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
