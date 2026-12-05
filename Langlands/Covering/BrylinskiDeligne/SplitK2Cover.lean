import Langlands.Covering.BrylinskiDeligne.FiniteFieldK2Cover
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergStatements
import Langlands.Covering.BrylinskiDeligne.SplitCoverFullSteinbergRootData
import Langlands.Covering.BrylinskiDeligne.SplitCoverKernelData

/-! # The central extension of a split reductive group by `K₂` over every field

Let `p` be a split pinning of a connected reductive group `G` over a field `k`, with pinned
torus `T`, let `C → D → G` be the simply connected cover of the derived group with a compatible
based pinning `q`, let `M` be a Chevalley model of `q.pinning`, let `St` be the full Steinberg
group of its Chevalley data (relations (A), (B) and (B′) together), let `Q` be a Weyl-invariant
quadratic form on the cocharacters of `T`, and let `δ = (D, η)` be a bisector datum of `Q`, with
bisector cover `E_D` of `T(k)`.

* `SteinbergTorusCover q M δ E`: a central extension `E` of `G(k)` by `K₂(k)` with a map from
  `St` over `St → C(k) → G(k)` and a map from `E_D` over `T(k) → G(k)` that is the identity on
  `K₂(k)`, such that the torus word `h_α(a)` of a simple root goes to the lift
  `({η(α^∨), a}, α^∨(a))` of `E_D`, conjugation by an element of `E_D` acts on the image of `St`
  through the ambient torus action, and the two images generate `E`.
* `SteinbergTorusCover.torusPullbackEquiv`: the pullback of such an `E` to `T(k)` is `E_D`.
* `steinbergCover`: from the hypotheses `FullKernelData` on `St` and the equivariance
  proposition, the antidiagonal quotient of the pushout of `St` and `E_D` is such a cover.
* `fullKernelData`: the hypotheses `FullKernelData` follow from the presentation, universality
  and kernel-symbol statements for the full pinned Steinberg group, over the fields of
  Steinberg's universality theorem (`SteinbergFieldCondition`).
* `finiteCover`: over a finite field `K₂(k)` is trivial and `G(k)` itself is such a cover.
* `exists_steinbergTorusCover`: from the four statements, such a cover exists over every field.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h)

local notation "coverChoice" => p.derivedCoverChoice d π h

local instance : q.pinning.rootDatum.IsReduced := q.pinning.isReduced

private theorem map_points_comp {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of k))}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (x : rationalPoints G₁) :
    rationalPoints.map g (rationalPoints.map f x) = rationalPoints.map (f ≫ g) x := by
  simp only [rationalPoints.map_apply, Category.assoc, Grp.comp_hom_hom]

omit [IsAffineHom C.X.hom] in
/-- The two routes from the preimage torus to `G(k)` agree. -/
private theorem torusMap_scToTorus
    (s : rationalPoints (CommGroupScheme.toGrp
      (AlgebraicFundamentalGroup.Choice.scTorus (coverChoice)))) :
    torusMap (coverChoice) (SplitCoverCorootComparison.scToTorus (p := p) (h := h) s) =
      derivedMap (coverChoice) (SplitCoverCorootComparison.scInclusion (p := p) (h := h) s) := by
  change rationalPoints.map p.inclusion (SplitCoverCorootComparison.scToTorus (p := p) (h := h) s) =
    rationalPoints.map (π ≫ d) (SplitCoverCorootComparison.scInclusion (p := p) (h := h) s)
  simp only [SplitCoverCorootComparison.scToTorus, SplitCoverCorootComparison.scInclusion,
    map_points_comp]
  exact congrArg (fun f => rationalPoints.map f s) (subgroupIntersection_condition
    (π ≫ d) p.inclusion).symm

/-- Steinberg's condition on the field for the root system of the cover: `k` is infinite, or
finite with more than four elements and, when some simple root is orthogonal to all other simple
roots, not with nine elements. -/
def SteinbergFieldCondition : Prop :=
  Infinite k ∨ (4 < Nat.card k ∧ (Nat.card k ≠ 9 ∨
    ∀ a ∈ q.pinning.base.support, ∃ b ∈ q.pinning.base.support, b ≠ a ∧
      q.pinning.rootDatum.pairing a b ≠ 0))

/-- A field that fails Steinberg's condition is finite. -/
theorem finite_of_not_steinbergFieldCondition (hk : ¬ SteinbergFieldCondition q) : Finite k :=
  not_infinite_iff_finite.1 fun h => hk (Or.inl h)

section Cover

variable {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k) {Q : WeylInvariantQuadraticForm p}
  (δ : BisectorDatum p Q)

/-- A central extension `E` of `G(k)` by `K₂(k)` with a map from the full Steinberg group of the
cover lying over `St → C(k) → G(k)` and a map from the bisector cover `E_D` of `T(k)` lying over
`T(k) → G(k)` and equal to the inclusion on `K₂(k)`, subject to the relations of
Brylinski–Deligne §11 in the form of Gan–Gao §2.4–§2.6: the torus word `h_α(a)` of a simple root
goes to the lift `({η(α^∨), a}, α^∨(a))` of `E_D` (Gan–Gao, Proposition 2.5); conjugation by an
element of `E_D` over `t ∈ T(k)` acts on the image of the Steinberg group by
`x_α(c) ↦ x_α(α(t) c)`; and the two images generate `E`. -/
structure SteinbergTorusCover (E : Type*) [Group E] where
  /-- The extension of `G(k)` by `K₂(k)`. -/
  extension : GroupExtension (MilnorK2 k) E (rationalPoints G)
  /-- The image of `K₂(k)` is central. -/
  central : extension.inl.range ≤ Subgroup.center E
  /-- The map from the full Steinberg group of the cover. -/
  steinbergHom : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo) →* E
  rightHom_steinbergHom (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    extension.rightHom (steinbergHom g) =
      derivedMap (coverChoice) (pinnedFullSteinbergProjection q.pinning M g)
  /-- The map from the bisector cover of the torus. -/
  torusHom : TorusK2Cover.Extension p.isSplitTorus δ.bisector →* E
  rightHom_torusHom (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    extension.rightHom (torusHom e) = torusMap (coverChoice)
      ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e)
  torusHom_inl (b : MilnorK2 k) :
    torusHom ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).inl b) = extension.inl b
  steinbergHom_torusWord (i : q.pinning.base.support) (x : kˣ) :
    steinbergHom (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) x) =
      torusHom (δ.torusCorootLift (q.simpleEquiv i) x)
  conj_steinbergHom (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector)
      (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    torusHom e * steinbergHom g * (torusHom e)⁻¹ =
      steinbergHom (ambientFullSteinbergTorusAction q
        ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e) g)
  generated (x : E) : ∃ g e, steinbergHom g * torusHom e = x

namespace SteinbergTorusCover

variable {q M δ} {E : Type*} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The map from the bisector cover to the pullback of the cover along `T(k) → G(k)`. -/
def torusPullbackHom :
    TorusK2Cover.Extension p.isSplitTorus δ.bisector →*
      Pullback S.extension.rightHom (torusMap (coverChoice)) :=
  pullbackLift _ _ S.torusHom (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom
    (MonoidHom.ext S.rightHom_torusHom)

/-- **The cover restricts to the bisector cover on the torus**, over the identities of `K₂(k)`
and `T(k)`. -/
def torusPullbackEquiv :
    (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).Equiv
      (pullbackExtension S.extension (torusMap (coverChoice))) :=
  GroupExtension.Equiv.ofMonoidHom S.torusPullbackHom
    (MonoidHom.ext fun b => Subtype.ext (Prod.ext (S.torusHom_inl b)
      ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom_inl b)))
    rfl

/-- The image of the bisector cover is the preimage of the image of `T(k)`. -/
theorem mem_torusHom_range_iff (x : E) :
    x ∈ S.torusHom.range ↔ S.extension.rightHom x ∈ (torusMap (coverChoice)).range := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨_, (S.rightHom_torusHom e).symm⟩
  · rintro ⟨t, ht⟩
    obtain ⟨e, rfl⟩ :=
      (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom_surjective t
    have hx : S.extension.rightHom ((S.torusHom e)⁻¹ * x) = 1 := by
      rw [map_mul, map_inv, S.rightHom_torusHom, ht, inv_mul_cancel]
    have hk : (S.torusHom e)⁻¹ * x ∈ S.extension.inl.range := by
      rw [S.extension.range_inl_eq_ker_rightHom]
      exact hx
    obtain ⟨b, hb⟩ := hk
    refine ⟨e * (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).inl b, ?_⟩
    rw [map_mul, S.torusHom_inl, hb, mul_inv_cancel_left]

end SteinbergTorusCover

/-! ### The construction from the full Steinberg group -/

/-- In an antidiagonal quotient, conjugation by the torus factor acts on the root factor through
the lifted action. -/
private theorem conj_rootFactor {A H E T G : Type*} [Group A] [Group H] [Group E] [Group T]
    [Group G] {f : H →* G} {j : T →* G} {S : GroupExtension A E T}
    (d : SplitCoverAssembly.Data f j S) (e : E) (x : H) :
    d.torusFactor e * d.rootFactor x * (d.torusFactor e)⁻¹ =
      d.rootFactor (d.action (S.rightHom e) x) := by
  simp only [SplitCoverAssembly.Data.torusFactor, SplitCoverAssembly.Data.rootFactor,
    MonoidHom.comp_apply]
  rw [← map_inv d.quotient, ← map_inv SemidirectProduct.inr, ← map_mul, ← map_mul,
    ← SemidirectProduct.inl_aut]
  rfl

/-- In an antidiagonal quotient, a product of a root factor and a torus factor is the image of a
pair, once a torus factor is moved to the root side. -/
private theorem rootFactor_mul_torusFactor {A H E T G : Type*} [Group A] [Group H] [Group E]
    [Group T] [Group G] {f : H →* G} {j : T →* G} {S : GroupExtension A E T}
    (d : SplitCoverAssembly.Data f j S) (z : H ⋊[d.liftedAction] E) {x y : H} {e : E}
    (he : d.torusFactor e = d.rootFactor x) (hc : y * x = x * y) (hz : x * y = z.left) :
    d.rootFactor y * d.torusFactor (e * z.right) = d.quotient z := by
  rw [map_mul, he, ← mul_assoc, ← map_mul, hc, hz, d.quotient_pair]

section Steinberg

variable {q M} (K : FullKernelData q M Q) (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u})

/-- The antidiagonal data of the pushout of the full Steinberg group and the bisector cover. -/
abbrev steinbergData :=
  SplitCoverCorootComparison.assemblyData (K.rootData hR) δ

/-- In the antidiagonal quotient, the image of `K₂(k)` under the root factor is its image under
the torus factor. -/
private theorem rootFactor_inl (b : MilnorK2 k) :
    (steinbergData δ K hR).rootFactor (K.extension.inl b) =
      (SplitCoverCorootComparison.extension (K.rootData hR) δ).inl b :=
  congrArg Prod.fst (congrArg Subtype.val
    (congrFun (SplitCoverCorootComparison.rootPullbackEquiv (K.rootData hR) δ).inl_comm b))

/-- Every element of the antidiagonal quotient is the image of an element of the full
Steinberg group times the image of an element of the bisector cover. -/
private theorem exists_steinberg_mul_torus (x : (steinbergData δ K hR).Cover) :
    ∃ g e, (steinbergData δ K hR).rootFactor (K.fromSteinberg g) *
      (steinbergData δ K hR).torusFactor e = x := by
  obtain ⟨z, rfl⟩ : ∃ z, (steinbergData δ K hR).quotient z = x :=
    QuotientGroup.mk'_surjective _ x
  obtain ⟨b, g, hbg⟩ := K.exists_eq z.left
  have hb : (steinbergData δ K hR).torusFactor
      ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).inl b) =
      (steinbergData δ K hR).rootFactor (K.extension.inl b) :=
    (rootFactor_inl δ K hR b).symm
  have hc : K.fromSteinberg g * K.extension.inl b = K.extension.inl b * K.fromSteinberg g :=
    Subgroup.mem_center_iff.1 (K.inl_mem_center b) _
  exact ⟨g, _, rootFactor_mul_torusFactor (steinbergData δ K hR) z hb hc hbg⟩

/-- **The cover of `G(k)` from the full Steinberg group.** The antidiagonal quotient of the
pushout of the full Steinberg group of the cover and the bisector cover of the torus, with the
root factor composed with the map from the Steinberg group and the torus factor. -/
def steinbergCover : SteinbergTorusCover q M δ (steinbergData δ K hR).Cover where
  extension := SplitCoverCorootComparison.extension (K.rootData hR) δ
  central := SplitCoverCorootComparison.extension_central (K.rootData hR) δ
  steinbergHom := (steinbergData δ K hR).rootFactor.comp K.fromSteinberg
  rightHom_steinbergHom g := by
    change (steinbergData δ K hR).projection ((steinbergData δ K hR).rootFactor
      (K.fromSteinberg g)) = _
    rw [SplitCoverAssembly.Data.projection_rootFactor]
    rfl
  torusHom := (steinbergData δ K hR).torusFactor
  rightHom_torusHom e := by
    change (steinbergData δ K hR).projection ((steinbergData δ K hR).torusFactor e) = _
    rw [SplitCoverAssembly.Data.projection_torusFactor]
    rfl
  torusHom_inl _ := rfl
  steinbergHom_torusWord i x :=
    SplitCoverCorootComparison.rootFactor_lift (K.rootData hR) δ i x
  conj_steinbergHom e g := by
    change (steinbergData δ K hR).torusFactor e *
        (steinbergData δ K hR).rootFactor (K.fromSteinberg g) *
        ((steinbergData δ K hR).torusFactor e)⁻¹ = _
    rw [conj_rootFactor]
    change (steinbergData δ K hR).rootFactor (K.torusEndomorphism _ (K.fromSteinberg g)) = _
    rw [FullKernelData.torusEndomorphism_fromSteinberg]
    rfl
  generated := exists_steinberg_mul_torus δ K hR

end Steinberg

/-! ### The hypotheses from the statements on the full Steinberg group -/

/-- From the presentation, universality and kernel-symbol statements for the full pinned
Steinberg group, the hypotheses `FullKernelData` hold for the cover over every field satisfying
Steinberg's condition. -/
theorem nonempty_fullKernelData (hP : PinnedFullSteinbergPresentationStatement.{u})
    (hU : PinnedFullSteinbergUniversalStatement.{u, u})
    (hK : PinnedFullSteinbergKernelSymbolStatement.{u}) (hk : SteinbergFieldCondition q) :
    Nonempty (FullKernelData q M Q) := by
  have hC : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
  obtain ⟨φ, hφ⟩ := hK k C q.pinning hC M (SplitCoverSteinbergRootData.coverForm q Q)
  refine ⟨⟨hU k C q.pinning hC hk M, φ, fun α a b => ?_, (hP k C q.pinning hC M).1⟩⟩
  rw [← SplitCoverSteinbergRootData.coverForm_coroot q Q α]
  exact hφ α a b

/-- A choice of the hypotheses `FullKernelData` from the statements on the full pinned Steinberg
group. -/
def fullKernelData (hP : PinnedFullSteinbergPresentationStatement.{u})
    (hU : PinnedFullSteinbergUniversalStatement.{u, u})
    (hK : PinnedFullSteinbergKernelSymbolStatement.{u}) (hk : SteinbergFieldCondition q) :
    FullKernelData q M Q :=
  Classical.choice (nonempty_fullKernelData q M hP hU hK hk)

/-! ### Finite fields -/

/-- The projection from the full Steinberg group is onto `C(k)` when the full torus-defect
projection is. -/
theorem pinnedFullSteinbergProjection_surjective
    (hs : Function.Surjective (pinnedFullTorusDefectProjection q.pinning M)) :
    Function.Surjective (pinnedFullSteinbergProjection q.pinning M) := by
  rw [← pinnedFullTorusDefectProjection_comp]
  exact hs.comp (FullSteinbergGroup.toTorusDefectQuotient_surjective _)

/-- **The cover over a finite field.** Milnor `K₂` of a finite field is trivial, and `G(k)`
itself, with the identity projection, is the cover: the Steinberg group maps through `C(k)` and
the bisector cover through `T(k)`. -/
def finiteCover [Finite k] (hP : PinnedFullSteinbergPresentationStatement.{u})
    (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u}) :
    SteinbergTorusCover q M δ (rationalPoints G) where
  extension := FiniteFieldK2Cover.groupExtension (rationalPoints G)
  central := FiniteFieldK2Cover.central (rationalPoints G)
  steinbergHom := (derivedMap (coverChoice)).comp (pinnedFullSteinbergProjection q.pinning M)
  rightHom_steinbergHom _ := rfl
  torusHom := (torusMap (coverChoice)).comp
    (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom
  rightHom_torusHom _ := rfl
  torusHom_inl b := by
    change torusMap (coverChoice)
      ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom
        ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).inl b)) = 1
    rw [GroupExtension.rightHom_inl, map_one]
  steinbergHom_torusWord i x := by
    change derivedMap (coverChoice) (pinnedFullSteinbergProjection q.pinning M
        (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) x)) =
      torusMap (coverChoice) ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom
        (δ.torusCorootLift (q.simpleEquiv i) x))
    rw [BisectorDatum.rightHom_torusCorootLift, ← SplitCoverCorootComparison.scToTorus_scCoroot,
      torusMap_scToTorus, SplitCoverCorootComparison.scInclusion_scCoroot,
      pinnedFullSteinbergProjection_torusWord]
    simp only [SplitPinning.simpleCorootPoint, MonoidHom.comp_apply, rationalPoints.map_apply,
      MulEquiv.coe_toMonoidHom, SplitPinning.corootHom_hom_hom, Category.assoc]
  conj_steinbergHom e g := by
    change torusMap (coverChoice) _ * derivedMap (coverChoice) _ *
      (torusMap (coverChoice) _)⁻¹ = derivedMap (coverChoice) _
    exact (FullKernelData.derivedMap_torusAction hR _ g).symm
  generated x := by
    obtain ⟨c, t, hct⟩ := exists_derived_mul_torus (coverChoice) p.isSplitTorus x
    have hC : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
    obtain ⟨g, rfl⟩ := pinnedFullSteinbergProjection_surjective q M
      (hP k C q.pinning hC M).2 c
    obtain ⟨e, rfl⟩ :=
      (TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom_surjective t
    exact ⟨g, e, hct⟩

/-! ### Every field -/

/-- **Existence of the cover over every field.** From the presentation, universality and
kernel-symbol statements for the full pinned Steinberg group and the equivariance proposition,
every split reductive group with a simply connected derived cover, a Chevalley model of its
pinning and a bisector datum has a cover in the sense of `SteinbergTorusCover`: over the fields
of Steinberg's condition the antidiagonal quotient `steinbergCover`, over the other (finite)
fields the group of rational points itself. -/
theorem exists_steinbergTorusCover (hP : PinnedFullSteinbergPresentationStatement.{u})
    (hU : PinnedFullSteinbergUniversalStatement.{u, u})
    (hK : PinnedFullSteinbergKernelSymbolStatement.{u})
    (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u}) :
    ∃ (E : Type u) (_ : Group E), Nonempty (SteinbergTorusCover q M δ E) := by
  by_cases hk : SteinbergFieldCondition q
  · exact ⟨_, inferInstance, ⟨steinbergCover δ (fullKernelData q M hP hU hK hk) hR⟩⟩
  · have : Finite k := finite_of_not_steinbergFieldCondition q hk
    exact ⟨_, inferInstance, ⟨finiteCover q M δ hP hR⟩⟩

end Cover

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
