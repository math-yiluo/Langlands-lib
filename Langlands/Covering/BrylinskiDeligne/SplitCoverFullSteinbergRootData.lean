import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergProjection
import Langlands.Covering.BrylinskiDeligne.SplitCoverSteinbergRootData

/-! # Root data for the simple-coroot comparison from the full Steinberg group of the cover

Let `p` be a split pinning of `G` over a field `k`, let `C → D → G` be the simply connected
derived cover, and let `q` be a pinning of `C` on the full preimage of the pinned torus `T`
of `p`. Fix a Chevalley model `M` of `q.pinning` and let `St` be the full Steinberg group of
its Chevalley data, with the relations (A), (B) and (B′) together, and projection
`St → C(k)`. The root system of `C` may be reducible and may have components of rank one.

* `ambientFullSteinbergTorusAction`: `T(k)` acts on `St` by `x_α(c) ↦ x_α(α(t) c)`, where
  `α(t)` is the value of the matched root of `G`. On the image of the torus of `C` it is the
  action of that torus (`ambientFullSteinbergTorusAction_map`).
* `FullKernelData`: the projection `St → C(k)` is a universal central extension, a
  homomorphism from its kernel to `K₂(k)` sends each torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` to
  `{a, b} ^ Q(α^∨)`, and the projection from the full torus-defect quotient is injective.
* `FullKernelData.extension`: the pushout of `St` along that homomorphism, a central extension
  of `C(k)` by `K₂(k)`.
* `FullKernelData.rootData`: the data `SplitCoverCorootComparison.RootData` on that extension,
  with the images of the torus words `h_α(a)` of the simple roots as lifts and the action of
  `T(k)` induced from `ambientFullSteinbergTorusAction`. The projection law of the action uses
  the proposition `SplitPinning.DerivedCoverRootEquivarianceStatement`, which is a hypothesis.

The construction is the one of `SplitCoverSteinbergRootData.KernelData.rootData`, with the
full Steinberg group in place of the Steinberg group of one rank branch.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitCoverFullSteinbergRootData

open SplitCoverSteinbergRootData (ambientRoot ambientTorusRootCharacters
  ambientTorusRootCharacters_map derivedMap_pinnedSteinbergRoot)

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

private theorem fullTorusDefect_eq {I : Type u} (S : SteinbergPresentationData I) (α : I)
    (a b : kˣ) :
    FullSteinbergGroup.torusDefect (F := k) S α a b =
      FullSteinbergGroup.torusWord S α a * FullSteinbergGroup.torusWord S α b *
        (FullSteinbergGroup.torusWord S α (a * b))⁻¹ :=
  rfl

section Labelling

variable {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}

/-- The root scalars `α ↦ α(t)` of a point `t` of the ambient torus, as compatible functions
for the full Steinberg presentation of the cover. -/
def ambientFullTorusRootCharacters :
    rationalPoints p.torus.toGrp →*
      (chevalleySteinbergData CD .atLeastTwo).fullRootCharacters k :=
  ambientTorusRootCharacters q .atLeastTwo

@[simp]
theorem ambientFullTorusRootCharacters_apply (t : rationalPoints p.torus.toGrp)
    (a : q.pinning.rootIndex) :
    (ambientFullTorusRootCharacters q (CD := CD) t : q.pinning.rootIndex → kˣ) a =
      p.charEval (ambientRoot q a) t :=
  rfl

/-- The ambient torus acts on the full Steinberg group of the cover by
`x_α(c) ↦ x_α(α(t) c)`, with `α(t)` the value of the matched root of `G`. -/
def ambientFullSteinbergTorusAction :
    rationalPoints p.torus.toGrp →*
      MulAut (FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :=
  (FullSteinbergGroup.characterAction _).comp (ambientFullTorusRootCharacters q)

@[simp]
theorem ambientFullSteinbergTorusAction_rootGenerator (t : rationalPoints p.torus.toGrp)
    (a : q.pinning.rootIndex) (s : k) :
    ambientFullSteinbergTorusAction q (CD := CD) t (FullSteinbergGroup.rootGenerator _ a s) =
      FullSteinbergGroup.rootGenerator _ a ((p.charEval (ambientRoot q a) t : k) * s) :=
  FullSteinbergGroup.characterAction_rootGenerator _ _ a s

/-- On the image of a point of the torus of the cover, the action is the pinned torus action
of the cover. -/
theorem ambientFullSteinbergTorusAction_map (s : rationalPoints q.pinning.torus.toGrp) :
    ambientFullSteinbergTorusAction q (CD := CD)
        (rationalPoints.map
          (CommGroupScheme.groupHom (q.torusIso.hom ≫ (coverChoice).scToTorus)) s) =
      pinnedFullSteinbergTorusAction q.pinning (D := CD) s :=
  congrArg (FullSteinbergGroup.characterAction (chevalleySteinbergData CD .atLeastTwo))
    (ambientTorusRootCharacters_map q (CD := CD) .atLeastTwo s)

/-- The action on a torus word: `h_α(a) ↦ (h_α(a) h_α(c) h_α(ac)⁻¹)⁻¹ h_α(a)` with `c = α(t)`. -/
theorem ambientFullSteinbergTorusAction_torusWord (t : rationalPoints p.torus.toGrp)
    (α : q.pinning.rootIndex) (a : kˣ) :
    ambientFullSteinbergTorusAction q (CD := CD) t (FullSteinbergGroup.torusWord _ α a) =
      (FullSteinbergGroup.torusDefect _ α a (p.charEval (ambientRoot q α) t))⁻¹ *
        FullSteinbergGroup.torusWord _ α a := by
  rw [fullTorusDefect_eq]
  simp only [ambientFullSteinbergTorusAction, MonoidHom.comp_apply,
    FullSteinbergGroup.characterAction_torusWord, ambientFullTorusRootCharacters_apply]
  rw [mul_comm (p.charEval (ambientRoot q α) t) a]
  group

/-- The action on a torus defect: with `c = α(t)`,
`h_α(a) h_α(b) h_α(ab)⁻¹ ↦ (h_α(a) h_α(c) h_α(ac)⁻¹)⁻¹ h_α(a) h_α(cb) h_α(acb)⁻¹`. -/
theorem ambientFullSteinbergTorusAction_torusDefect (t : rationalPoints p.torus.toGrp)
    (α : q.pinning.rootIndex) (a b : kˣ) :
    ambientFullSteinbergTorusAction q (CD := CD) t (FullSteinbergGroup.torusDefect _ α a b) =
      (FullSteinbergGroup.torusDefect _ α a (p.charEval (ambientRoot q α) t))⁻¹ *
        FullSteinbergGroup.torusDefect _ α a (p.charEval (ambientRoot q α) t * b) := by
  rw [fullTorusDefect_eq, fullTorusDefect_eq, fullTorusDefect_eq]
  simp only [ambientFullSteinbergTorusAction, MonoidHom.comp_apply, map_mul, map_inv,
    FullSteinbergGroup.characterAction_torusWord, ambientFullTorusRootCharacters_apply]
  rw [mul_comm (p.charEval (ambientRoot q α) t) a,
    mul_left_comm (p.charEval (ambientRoot q α) t) a b]
  group

end Labelling

section Steinberg

variable {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k)

/-- Torus defects lie in the kernel of the projection of the full Steinberg group of the
cover. -/
theorem torusDefect_mem_ker (α : q.pinning.rootIndex) (a b : kˣ) :
    FullSteinbergGroup.torusDefect (chevalleySteinbergData CD .atLeastTwo) α a b ∈
      (pinnedFullSteinbergProjection q.pinning M).ker :=
  (pinnedFullSteinbergProjection q.pinning M).mem_ker.2
    (pinnedFullSteinbergProjection_torusDefect q.pinning M α a b)

/-- The hypotheses on the full Steinberg group of the cover used to build the root data: the
projection to `C(k)` is a universal central extension, a homomorphism from its kernel to
`K₂(k)` sends the torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` of every root `α` to
`{a, b} ^ Q(α^∨)` for the matched coroot `α^∨` of `G`, and the projection from the full
torus-defect quotient is injective. -/
structure FullKernelData (Q : WeylInvariantQuadraticForm p) where
  universal : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection q.pinning M)
  symbol : (pinnedFullSteinbergProjection q.pinning M).ker →* MilnorK2 k
  symbol_torusDefect (α : q.pinning.rootIndex) (a b : kˣ) :
    symbol ⟨_, torusDefect_mem_ker q M α a b⟩ =
      MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))
  torusDefect_injective : Function.Injective (pinnedFullTorusDefectProjection q.pinning M)

namespace FullKernelData

variable {q M} {Q : WeylInvariantQuadraticForm p} (K : FullKernelData q M Q)

/-- The full Steinberg group of the cover as a central extension of `C(k)` by the kernel. -/
abbrev steinbergExtension :
    GroupExtension (pinnedFullSteinbergProjection q.pinning M).ker
      (FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) (rationalPoints C) :=
  K.universal.isCentralExtension.toGroupExtension

theorem steinbergExtension_central :
    K.steinbergExtension.inl.range ≤ Subgroup.center _ :=
  IsCentralExtension.toGroupExtension_range_inl_le_center _

/-- The symbol homomorphism with values in the centre of `K₂(k)`. -/
def centerSymbol :
    (pinnedFullSteinbergProjection q.pinning M).ker →* Subgroup.center (MilnorK2 k) :=
  K.symbol.codRestrict _ fun _ => Subgroup.mem_center_iff.2 fun _ => mul_comm _ _

/-- The pushout of the full Steinberg group of the cover along the symbol homomorphism. -/
abbrev Cover :=
  CentralPushout K.steinbergExtension K.steinbergExtension_central K.centerSymbol

/-- The pushout as a central extension of `C(k)` by `K₂(k)`. -/
abbrev extension : GroupExtension (MilnorK2 k) K.Cover (rationalPoints C) :=
  centralPushoutExtension K.steinbergExtension K.steinbergExtension_central K.centerSymbol

/-- The map from the full Steinberg group of the cover to the pushout. -/
abbrev fromSteinberg : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo) →* K.Cover :=
  centralPushoutFromOld K.steinbergExtension K.steinbergExtension_central K.centerSymbol

/-- An element of the kernel goes to the image of its symbol. -/
theorem fromSteinberg_ker (z : (pinnedFullSteinbergProjection q.pinning M).ker) :
    K.fromSteinberg z = K.extension.inl (K.symbol z) :=
  (DFunLike.congr_fun (centralPushout_agree K.steinbergExtension K.steinbergExtension_central
    K.centerSymbol) z).symm

theorem extension_rightHom_fromSteinberg
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    K.extension.rightHom (K.fromSteinberg g) = pinnedFullSteinbergProjection q.pinning M g :=
  rfl

/-- The image of `K₂(k)` is central in the pushout. -/
theorem inl_mem_center (b : MilnorK2 k) : K.extension.inl b ∈ Subgroup.center K.Cover := by
  rw [Subgroup.mem_center_iff]
  intro x
  obtain ⟨⟨b', g⟩, rfl⟩ := QuotientGroup.mk'_surjective _ x
  have hx : QuotientGroup.mk' _ (b', g) = K.extension.inl b' * K.fromSteinberg g :=
    centralPushoutQuotient_pair _ _ _ b' g
  rw [hx]
  exact (((Commute.all b b').map K.extension.inl).mul_right
    (centralPushout_commute _ _ _ b g)).eq.symm

/-- Every element of the pushout is the product of an element of `K₂(k)` and the image of an
element of the full Steinberg group. -/
theorem exists_eq (x : K.Cover) : ∃ b g, K.extension.inl b * K.fromSteinberg g = x := by
  obtain ⟨⟨b, g⟩, rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact ⟨b, g, (centralPushoutQuotient_pair _ _ _ b g).symm⟩

theorem conj_inl_mul (b : MilnorK2 k) (y w : K.Cover) :
    MulAut.conj (K.extension.inl b * y) w = MulAut.conj y w := by
  rw [map_mul, MulAut.mul_apply, MulAut.conj_apply (K.extension.inl b),
    ← Subgroup.mem_center_iff.1 (K.inl_mem_center b), mul_inv_cancel_right]

include K in
/-- The kernel of the projection is generated by the torus defects. -/
theorem ker_le_closure :
    (pinnedFullSteinbergProjection q.pinning M).ker ≤
      Subgroup.closure (⋃ (α : q.pinning.rootIndex) (a : kˣ) (b : kˣ),
        {FullSteinbergGroup.torusDefect (chevalleySteinbergData CD .atLeastTwo) α a b}) := by
  set Sd := ⋃ (α : q.pinning.rootIndex) (a : kˣ) (b : kˣ),
    {FullSteinbergGroup.torusDefect (chevalleySteinbergData CD .atLeastTwo) α a b}
  have hSd : Sd ⊆ (pinnedFullSteinbergProjection q.pinning M).ker := by
    simp only [Sd, Set.iUnion_subset_iff, Set.singleton_subset_iff]
    exact fun α a b => torusDefect_mem_ker q M α a b
  have hcen : Subgroup.closure Sd ≤ Subgroup.center _ :=
    ((Subgroup.closure_le _).2 hSd).trans K.universal.isCentralExtension.2
  have := Subgroup.normal_of_le_center hcen
  rw [ker_pinnedFullSteinbergProjection_of_injective q.pinning M K.torusDefect_injective]
  exact Subgroup.normalClosure_le_normal Subgroup.subset_closure

/-- The ambient torus action preserves the kernel and the symbol homomorphism. -/
theorem torusAction_kernel (t : rationalPoints p.torus.toGrp)
    (z : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo))
    (hz : z ∈ (pinnedFullSteinbergProjection q.pinning M).ker) :
    ∃ hσ : ambientFullSteinbergTorusAction q t z ∈ (pinnedFullSteinbergProjection q.pinning M).ker,
      K.symbol ⟨_, hσ⟩ = K.symbol ⟨z, hz⟩ := by
  set κ := (pinnedFullSteinbergProjection q.pinning M).ker
  set σ := ambientFullSteinbergTorusAction q (CD := CD) t
  set Sd := ⋃ (α : q.pinning.rootIndex) (a : kˣ) (b : kˣ),
    {FullSteinbergGroup.torusDefect (chevalleySteinbergData CD .atLeastTwo) α a b}
  have hKd : Subgroup.closure Sd ≤ κ := by
    rw [Subgroup.closure_le]
    simp only [Sd, Set.iUnion_subset_iff, Set.singleton_subset_iff]
    exact fun α a b => torusDefect_mem_ker q M α a b
  have key : ∀ x (hx : x ∈ Subgroup.closure Sd),
      ∃ hσ : σ x ∈ κ, K.symbol ⟨σ x, hσ⟩ = K.symbol ⟨x, hKd hx⟩ := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      have hx' := hx
      simp only [Sd, Set.mem_iUnion, Set.mem_singleton_iff] at hx'
      obtain ⟨α, a, b, rfl⟩ := hx'
      set c := p.charEval (ambientRoot q α) t
      have e := ambientFullSteinbergTorusAction_torusDefect q (CD := CD) t α a b
      have hm : σ (FullSteinbergGroup.torusDefect _ α a b) ∈ κ := by
        rw [e]
        exact κ.mul_mem (κ.inv_mem (torusDefect_mem_ker q M α a c))
          (torusDefect_mem_ker q M α a (c * b))
      refine ⟨hm, ?_⟩
      have e1 : (⟨σ (FullSteinbergGroup.torusDefect _ α a b), hm⟩ : κ) =
          (⟨_, torusDefect_mem_ker q M α a c⟩ : κ)⁻¹ *
            ⟨_, torusDefect_mem_ker q M α a (c * b)⟩ :=
        Subtype.ext e
      rw [e1, map_mul, map_inv, K.symbol_torusDefect, K.symbol_torusDefect,
        K.symbol_torusDefect, SteinbergSymbol.map_mul_right, mul_zpow, inv_mul_cancel_left]
    | one =>
      have h1 : σ 1 ∈ κ := by
        rw [map_one]
        exact κ.one_mem
      refine ⟨h1, ?_⟩
      have e1 : (⟨σ 1, h1⟩ : κ) = 1 := Subtype.ext (map_one σ)
      have e2 : (⟨1, hKd (one_mem _)⟩ : κ) = 1 := rfl
      rw [e1, e2]
    | mul x y hx hy ihx ihy =>
      obtain ⟨hσx, ex⟩ := ihx
      obtain ⟨hσy, ey⟩ := ihy
      have hxy : σ (x * y) ∈ κ := by
        rw [map_mul]
        exact κ.mul_mem hσx hσy
      refine ⟨hxy, ?_⟩
      have e1 : (⟨σ (x * y), hxy⟩ : κ) = ⟨σ x, hσx⟩ * ⟨σ y, hσy⟩ :=
        Subtype.ext (map_mul σ x y)
      have e2 : (⟨x * y, hKd (mul_mem hx hy)⟩ : κ) = ⟨x, hKd hx⟩ * ⟨y, hKd hy⟩ := rfl
      rw [e1, e2, map_mul, map_mul, ex, ey]
    | inv x hx ihx =>
      obtain ⟨hσx, ex⟩ := ihx
      have hi : σ x⁻¹ ∈ κ := by
        rw [map_inv]
        exact κ.inv_mem hσx
      refine ⟨hi, ?_⟩
      have e1 : (⟨σ x⁻¹, hi⟩ : κ) = (⟨σ x, hσx⟩ : κ)⁻¹ := Subtype.ext (map_inv σ x)
      have e2 : (⟨x⁻¹, hKd (inv_mem hx)⟩ : κ) = (⟨x, hKd hx⟩ : κ)⁻¹ := rfl
      rw [e1, e2, map_inv, map_inv, ex]
  exact key z (K.ker_le_closure hz)

/-- The image of `K₂(k)` commutes with the image of the twisted full Steinberg group. -/
theorem torusEndomorphism_comm (t : rationalPoints p.torus.toGrp) (b : MilnorK2 k)
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    Commute (K.extension.inl b)
      ((K.fromSteinberg.comp (ambientFullSteinbergTorusAction q t).toMonoidHom) g) :=
  centralPushout_commute _ _ _ b _

/-- The twisted map from the full Steinberg group agrees with the symbol on the kernel. -/
theorem torusEndomorphism_agree (t : rationalPoints p.torus.toGrp) :
    K.extension.inl.comp ((Subgroup.center (MilnorK2 k)).subtype.comp K.centerSymbol) =
      (K.fromSteinberg.comp (ambientFullSteinbergTorusAction q t).toMonoidHom).comp
        K.steinbergExtension.inl := by
  refine MonoidHom.ext fun z => ?_
  obtain ⟨hσ, e⟩ := K.torusAction_kernel t z z.2
  exact (congrArg K.extension.inl e).symm.trans (K.fromSteinberg_ker ⟨_, hσ⟩).symm

/-- The endomorphism of the pushout induced by a point of the ambient torus. -/
def torusEndomorphism (t : rationalPoints p.torus.toGrp) : K.Cover →* K.Cover :=
  centralPushoutLift K.steinbergExtension K.steinbergExtension_central K.centerSymbol
    K.extension.inl (K.fromSteinberg.comp (ambientFullSteinbergTorusAction q t).toMonoidHom)
    (K.torusEndomorphism_comm t) (K.torusEndomorphism_agree t)

theorem torusEndomorphism_inl (t : rationalPoints p.torus.toGrp) (b : MilnorK2 k) :
    K.torusEndomorphism t (K.extension.inl b) = K.extension.inl b :=
  DFunLike.congr_fun (centralPushoutLift_comp_inl K.steinbergExtension
    K.steinbergExtension_central K.centerSymbol _ _ (K.torusEndomorphism_comm t)
    (K.torusEndomorphism_agree t)) b

theorem torusEndomorphism_fromSteinberg (t : rationalPoints p.torus.toGrp)
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    K.torusEndomorphism t (K.fromSteinberg g) =
      K.fromSteinberg (ambientFullSteinbergTorusAction q t g) :=
  DFunLike.congr_fun (centralPushoutLift_comp_fromOld K.steinbergExtension
    K.steinbergExtension_central K.centerSymbol _ _ (K.torusEndomorphism_comm t)
    (K.torusEndomorphism_agree t)) g

theorem torusEndomorphism_one : K.torusEndomorphism 1 = MonoidHom.id _ := by
  apply centralPushout_hom_ext
  · exact MonoidHom.ext fun b => K.torusEndomorphism_inl 1 b
  · refine MonoidHom.ext fun g => ?_
    change K.torusEndomorphism 1 (K.fromSteinberg g) = K.fromSteinberg g
    rw [torusEndomorphism_fromSteinberg, map_one, MulAut.one_apply]

theorem torusEndomorphism_mul (t s : rationalPoints p.torus.toGrp) :
    K.torusEndomorphism (t * s) = (K.torusEndomorphism t).comp (K.torusEndomorphism s) := by
  apply centralPushout_hom_ext
  · refine MonoidHom.ext fun b => ?_
    change K.torusEndomorphism (t * s) (K.extension.inl b) =
      K.torusEndomorphism t (K.torusEndomorphism s (K.extension.inl b))
    rw [torusEndomorphism_inl, torusEndomorphism_inl, torusEndomorphism_inl]
  · refine MonoidHom.ext fun g => ?_
    change K.torusEndomorphism (t * s) (K.fromSteinberg g) =
      K.torusEndomorphism t (K.torusEndomorphism s (K.fromSteinberg g))
    rw [torusEndomorphism_fromSteinberg, torusEndomorphism_fromSteinberg,
      torusEndomorphism_fromSteinberg, map_mul, MulAut.mul_apply]

/-- The action of the ambient torus on the pushout. -/
def torusAction : rationalPoints p.torus.toGrp →* MulAut K.Cover where
  toFun t := MonoidHom.toMulEquiv (K.torusEndomorphism t) (K.torusEndomorphism t⁻¹)
    (by rw [← torusEndomorphism_mul, inv_mul_cancel, torusEndomorphism_one])
    (by rw [← torusEndomorphism_mul, mul_inv_cancel, torusEndomorphism_one])
  map_one' := MulEquiv.ext fun x => by
    change K.torusEndomorphism 1 x = x
    rw [torusEndomorphism_one, MonoidHom.id_apply]
  map_mul' t s := MulEquiv.ext fun x => by
    change K.torusEndomorphism (t * s) x = K.torusEndomorphism t (K.torusEndomorphism s x)
    rw [torusEndomorphism_mul, MonoidHom.comp_apply]

theorem torusAction_apply (t : rationalPoints p.torus.toGrp) (x : K.Cover) :
    K.torusAction t x = K.torusEndomorphism t x :=
  rfl

/-- The action on the full Steinberg group lifts conjugation in `G(k)`. -/
theorem derivedMap_torusAction (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u})
    (t : rationalPoints p.torus.toGrp)
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    SplitReductiveCoverAssembly.derivedMap (coverChoice)
        (pinnedFullSteinbergProjection q.pinning M (ambientFullSteinbergTorusAction q t g)) =
      rationalPoints.map p.inclusion t *
        SplitReductiveCoverAssembly.derivedMap (coverChoice)
          (pinnedFullSteinbergProjection q.pinning M g) *
        (rationalPoints.map p.inclusion t)⁻¹ := by
  let F := (SplitReductiveCoverAssembly.derivedMap (coverChoice)).comp
    (pinnedFullSteinbergProjection q.pinning M)
  have he : F.comp (ambientFullSteinbergTorusAction q t).toMonoidHom =
      (MulAut.conj (rationalPoints.map p.inclusion t)).toMonoidHom.comp F := by
    refine FullSteinbergGroup.hom_ext _ fun a s => ?_
    simp only [F, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ambientFullSteinbergTorusAction_rootGenerator, MulAut.conj_apply]
    show rationalPoints.map (π ≫ d)
        (pinnedFullSteinbergProjection q.pinning M (FullSteinbergGroup.rootGenerator _ a _)) =
      rationalPoints.map p.inclusion t *
        rationalPoints.map (π ≫ d)
          (pinnedFullSteinbergProjection q.pinning M (FullSteinbergGroup.rootGenerator _ a s)) *
        (rationalPoints.map p.inclusion t)⁻¹
    rw [pinnedFullSteinbergProjection_rootGenerator, pinnedFullSteinbergProjection_rootGenerator]
    exact (derivedMap_pinnedSteinbergRoot q M hR t a s).symm
  exact DFunLike.congr_fun he g

include K in
/-- At the image of a point `s` of the preimage torus, the action on the full Steinberg group
is conjugation by any element over `s`. -/
theorem torusAction_scToTorus
    (s : rationalPoints (CommGroupScheme.toGrp
      (AlgebraicFundamentalGroup.Choice.scTorus (coverChoice))))
    (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo))
    (hg : pinnedFullSteinbergProjection q.pinning M g =
      SplitCoverCorootComparison.scInclusion (p := p) (h := h) s) :
    ambientFullSteinbergTorusAction q (SplitCoverCorootComparison.scToTorus (p := p) (h := h) s) =
      MulAut.conj g := by
  obtain ⟨s', rfl⟩ : ∃ s', rationalPoints.map (CommGroupScheme.groupHom q.torusIso.hom) s' = s :=
    ⟨_, (rationalPoints.mapEquiv (CommGroupScheme.toGrpIso q.torusIso)).apply_symm_apply s⟩
  have h1 : SplitCoverCorootComparison.scToTorus (p := p) (h := h)
        (rationalPoints.map (CommGroupScheme.groupHom q.torusIso.hom) s') =
      rationalPoints.map
        (CommGroupScheme.groupHom (q.torusIso.hom ≫ (coverChoice).scToTorus)) s' := by
    exact map_points_comp _ _ s'
  have h2 : SplitCoverCorootComparison.scInclusion (p := p) (h := h)
        (rationalPoints.map (CommGroupScheme.groupHom q.torusIso.hom) s') =
      rationalPoints.map q.pinning.inclusion s' := by
    simp only [SplitCoverCorootComparison.scInclusion, map_points_comp, q.inclusion_eq]
  rw [h1, ambientFullSteinbergTorusAction_map,
    pinnedFullSteinbergTorusAction_eq_liftAut q.pinning M K.universal s', ← h2, ← hg]
  exact (K.universal.liftAut_unique _ (MulAut.conj g) fun e => by
    simp only [MulAut.conj_apply, map_mul, map_inv]).symm

/-- **The root data of the pushout.** The lifts are the images of the torus words of the simple
roots of the cover, and the ambient torus acts through its action on the full Steinberg
group. -/
def rootData (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u}) :
    SplitCoverCorootComparison.RootData q K.extension Q where
  central := by
    rintro _ ⟨b, rfl⟩
    exact K.inl_mem_center b
  lift i x := K.fromSteinberg (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) x)
  lift_projects i x := by
    change pinnedFullSteinbergProjection q.pinning M
      (FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) x) = _
    rw [pinnedFullSteinbergProjection_torusWord, SplitCoverCorootComparison.scInclusion_scCoroot]
    simp only [SplitPinning.simpleCorootPoint, MonoidHom.comp_apply, rationalPoints.map_apply,
      MulEquiv.coe_toMonoidHom, SplitPinning.corootHom_hom_hom, Category.assoc]
  lift_mul i x y := by
    have hd := torusDefect_mem_ker q M (i : q.pinning.rootIndex) x y
    have e : FullSteinbergGroup.torusWord (chevalleySteinbergData CD .atLeastTwo)
        (i : q.pinning.rootIndex) x *
        FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) y =
        FullSteinbergGroup.torusDefect _ (i : q.pinning.rootIndex) x y *
          FullSteinbergGroup.torusWord _ (i : q.pinning.rootIndex) (x * y) := by
      rw [fullTorusDefect_eq, inv_mul_cancel_right]
    rw [← map_mul, e, map_mul, K.fromSteinberg_ker ⟨_, hd⟩, K.symbol_torusDefect]
    exact (Subgroup.mem_center_iff.1 (K.inl_mem_center _) _).symm
  action := K.torusAction
  action_projects t x := by
    obtain ⟨b, g, rfl⟩ := K.exists_eq x
    rw [torusAction_apply, map_mul (K.torusEndomorphism t), torusEndomorphism_inl,
      torusEndomorphism_fromSteinberg, map_mul K.extension.rightHom,
      map_mul K.extension.rightHom, K.extension.rightHom_inl, one_mul, one_mul]
    exact derivedMap_torusAction hR t g
  action_inl t b := K.torusEndomorphism_inl t b
  action_lift t i x := by
    rw [torusAction_apply, torusEndomorphism_fromSteinberg,
      ambientFullSteinbergTorusAction_torusWord, map_mul, map_inv,
      K.fromSteinberg_ker ⟨_, torusDefect_mem_ker q M (i : q.pinning.rootIndex) x _⟩,
      K.symbol_torusDefect, SplitCoverSteinbergRootData.KernelData.actionCoefficient_eq, map_inv]
  action_inner x s hx := by
    obtain ⟨b, g, rfl⟩ := K.exists_eq x
    have hg : pinnedFullSteinbergProjection q.pinning M g =
        SplitCoverCorootComparison.scInclusion (p := p) (h := h) s := by
      have hx' := hx
      rw [map_mul, K.extension.rightHom_inl, one_mul] at hx'
      exact hx'
    have hσ := K.torusAction_scToTorus s g hg
    have key : K.torusEndomorphism (SplitCoverCorootComparison.scToTorus (p := p) (h := h) s) =
        (MulAut.conj (K.extension.inl b * K.fromSteinberg g)).toMonoidHom := by
      apply centralPushout_hom_ext
      · refine MonoidHom.ext fun c => ?_
        change K.torusEndomorphism _ (K.extension.inl c) =
          MulAut.conj (K.extension.inl b * K.fromSteinberg g) (K.extension.inl c)
        rw [torusEndomorphism_inl, MulAut.conj_apply,
          Subgroup.mem_center_iff.1 (K.inl_mem_center c), mul_inv_cancel_right]
      · refine MonoidHom.ext fun e => ?_
        change K.torusEndomorphism _ (K.fromSteinberg e) =
          MulAut.conj (K.extension.inl b * K.fromSteinberg g) (K.fromSteinberg e)
        rw [torusEndomorphism_fromSteinberg, hσ, conj_inl_mul, MulAut.conj_apply,
          MulAut.conj_apply, map_mul, map_mul, map_inv]
    exact MulEquiv.ext fun y => DFunLike.congr_fun key y

end FullKernelData

end Steinberg

end Langlands.Covering.BrylinskiDeligne.SplitCoverFullSteinbergRootData
