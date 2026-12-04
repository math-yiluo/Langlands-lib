import Langlands.Covering.BrylinskiDeligne.SplitCoverCorootComparison
import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergTorusAction
import Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceStatement
import Langlands.GroupTheory.ExtensionCentralPushout
import Langlands.GroupTheory.UniversalCentralExtension
import Langlands.KTheory.MilnorK2Laws

/-! # Root data for the simple-coroot comparison from the Steinberg group of the cover

Let `p` be a split pinning of `G` over a field `k`, let `C → D → G` be the simply connected
derived cover, and let `q` be a pinning of `C` on the full preimage of the pinned torus `T`
of `p`. Fix a Chevalley model `M` of `q.pinning` and a Steinberg rank, and let `St` be
the resulting Steinberg group with projection `St → C(k)`.

* `ambientRoot` matches a root of `C` with a root of `G`. These roots label the Steinberg
  data of `C` because pullback of characters from `T` to the torus of `C` is injective on
  the span of the roots of `G`.
* `ambientSteinbergTorusAction` acts by `x_α(c) ↦ x_α(α(t) c)` for `t ∈ T(k)`, where `α(t)`
  is the value of the matched root of `G`. At the image of a point of the torus of `C`,
  this agrees with the pinned action of that point.
* `KernelData` assumes that `St → C(k)` is a universal central extension, that a homomorphism
  from its kernel to `K₂(k)` sends each torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` to
  `{a, b} ^ Q(α^∨)`, and that the projection from the torus-defect quotient is injective.
* `KernelData.extension` is the pushout of `St` along that homomorphism, a central extension
  of `C(k)` by `K₂(k)`.
* `KernelData.rootData` constructs `SplitCoverCorootComparison.RootData` on that extension.
  The lifts are the images of the torus words `h_α(a)` of the simple roots and the action of
  `T(k)` descends from `ambientSteinbergTorusAction`. The projection law uses
  `SplitPinning.DerivedCoverRootEquivarianceStatement` as a hypothesis.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitCoverSteinbergRootData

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

private theorem torusDefect_eq {I : Type u} (S : SteinbergPresentationData I) (α : I)
    (a b : kˣ) :
    SteinbergGroup.torusDefect (F := k) S α a b =
      SteinbergGroup.torusWord S α a * SteinbergGroup.torusWord S α b *
        (SteinbergGroup.torusWord S α (a * b))⁻¹ :=
  rfl

section Labelling

/-- Pullback of characters from the ambient pinned torus to the pinned torus of the cover. -/
abbrev characterPullback : characterLattice p.torus →+ characterLattice q.pinning.torus :=
  characterLattice.comapHom
    (CommGroupScheme.groupHom (q.torusIso.hom ≫ (coverChoice).scToTorus))

/-- The root of `G` matched with the root of `C` of index `a`. -/
def ambientRoot (a : q.pinning.rootIndex) : characterLattice p.torus :=
  p.rootDatum.root (q.indexEquiv a)

theorem characterPullback_ambientRoot (a : q.pinning.rootIndex) :
    characterPullback q (ambientRoot q a) = q.pinning.rootDatum.root a :=
  q.root_eq a

/-- Pullback of characters is injective on the root span of `G`, since the simple roots of
`G` pull back to the linearly independent simple roots of `C`. -/
theorem eq_of_characterPullback_eq {u v : characterLattice p.torus}
    (hu : u ∈ Submodule.span ℤ (Set.range p.rootDatum.root))
    (hv : v ∈ Submodule.span ℤ (Set.range p.rootDatum.root))
    (huv : characterPullback q u = characterPullback q v) : u = v := by
  classical
  let wG : q.pinning.base.support → characterLattice p.torus := fun j => ambientRoot q j
  let wC : q.pinning.base.support → characterLattice q.pinning.torus :=
    fun j => q.pinning.rootDatum.root j
  have hC : LinearIndependent ℤ wC := q.pinning.base.linearIndepOn_root
  have hspan : Submodule.span ℤ (Set.range p.rootDatum.root) ≤
      Submodule.span ℤ (Set.range wG) := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine Submodule.span_mono ?_ (p.base.root_mem_span_int b)
    rintro _ ⟨j, hj, rfl⟩
    have hj' : q.indexEquiv.symm j ∈ q.pinning.base.support := by
      rw [q.simple_iff, Equiv.apply_symm_apply]
      exact hj
    exact ⟨⟨_, hj'⟩, by simp only [wG, ambientRoot, Equiv.apply_symm_apply]⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hspan (sub_mem hu hv))
  have h0 : ∑ j, c j • wC j = 0 := by
    have h1 := congrArg (characterPullback q) hc
    rw [map_sub, huv, sub_self, map_sum] at h1
    simpa only [map_zsmul, wG, wC, characterPullback_ambientRoot] using h1
  have hc0 : ∀ j, c j = 0 := Fintype.linearIndependent_iff.1 hC c h0
  rw [← sub_eq_zero, ← hc]
  simp only [hc0, zero_smul, Finset.sum_const_zero]

variable {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}

/-- The matched roots of `G` label the Steinberg data of the cover. The opposite index has the
negative root and each commutator term of bidegree `(i, j)` has root `iα + jβ`. -/
theorem ambientRoot_isRootLabelling (r : SteinbergRank) :
    (chevalleySteinbergData CD r).IsRootLabelling (ambientRoot q) := by
  have hC := chevalleySteinbergData_isRootLabelling CD r
  have hmem (a : q.pinning.rootIndex) :
      ambientRoot q a ∈ Submodule.span ℤ (Set.range p.rootDatum.root) :=
    Submodule.subset_span ⟨_, rfl⟩
  constructor
  · intro a
    refine eq_of_characterPullback_eq q (hmem _) (neg_mem (hmem a)) ?_
    rw [map_neg, characterPullback_ambientRoot, characterPullback_ambientRoot]
    exact hC.1 a
  · intro hr a b hab term hterm
    refine eq_of_characterPullback_eq q (hmem _)
      (add_mem (nsmul_mem (hmem a) _) (nsmul_mem (hmem b) _)) ?_
    rw [map_add, map_nsmul, map_nsmul, characterPullback_ambientRoot,
      characterPullback_ambientRoot, characterPullback_ambientRoot]
    exact hC.2 hr a b hab term hterm

/-- A point of the ambient torus gives the compatible root scalars `α ↦ α(t)`, using the
matched roots of `G`. -/
def ambientTorusRootCharacters (r : SteinbergRank) :
    rationalPoints p.torus.toGrp →* (chevalleySteinbergData CD r).rootCharacters k where
  toFun t := (chevalleySteinbergData CD r).labelledCharacter (ambientRoot_isRootLabelling q r)
    ((MonoidHom.eval t).toAdditive.comp (rationalCharacterEvalHom.comp
      (rationalCharacters.equivCharacterLattice p.torus).symm.toAddMonoidHom))
  map_one' := Subtype.ext (funext fun a =>
    (rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
      (ambientRoot q a))).map_one)
  map_mul' t s := Subtype.ext (funext fun a =>
    (rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
      (ambientRoot q a))).map_mul t s)

@[simp]
theorem ambientTorusRootCharacters_apply (r : SteinbergRank) (t : rationalPoints p.torus.toGrp)
    (a : q.pinning.rootIndex) :
    (ambientTorusRootCharacters q (CD := CD) r t : q.pinning.rootIndex → kˣ) a =
      p.charEval (ambientRoot q a) t :=
  rfl

/-- The ambient torus acts on the Steinberg group of the cover by `x_α(c) ↦ x_α(α(t) c)`. -/
def ambientSteinbergTorusAction (r : SteinbergRank) :
    rationalPoints p.torus.toGrp →* MulAut (SteinbergGroup k (chevalleySteinbergData CD r)) :=
  (SteinbergGroup.characterAction _).comp (ambientTorusRootCharacters q r)

/-- On each root generator the action scales the parameter by the matched ambient root. -/
theorem ambientSteinbergTorusAction_rootGenerator (r : SteinbergRank)
    (t : rationalPoints p.torus.toGrp) (a : q.pinning.rootIndex) (s : k) :
    ambientSteinbergTorusAction q (CD := CD) r t (SteinbergGroup.rootGenerator _ a s) =
      SteinbergGroup.rootGenerator _ a ((p.charEval (ambientRoot q a) t : k) * s) := by
  simp only [ambientSteinbergTorusAction, MonoidHom.comp_apply,
    SteinbergGroup.characterAction_rootGenerator, ambientTorusRootCharacters_apply]

/-- On the image of a point of the torus of the cover, the root scalars are those of the
pinned torus of the cover. -/
theorem ambientTorusRootCharacters_map (r : SteinbergRank)
    (s : rationalPoints q.pinning.torus.toGrp) :
    ambientTorusRootCharacters q (CD := CD) r
        (rationalPoints.map
          (CommGroupScheme.groupHom (q.torusIso.hom ≫ (coverChoice).scToTorus)) s) =
      pinnedTorusRootCharacters q.pinning (D := CD) r s := by
  apply Subtype.ext
  funext a
  rw [ambientTorusRootCharacters_apply, pinnedTorusRootCharacters_apply]
  show rationalCharacterEval _ (rationalPoints.map _ s) = rationalCharacterEval _ s
  rw [← rationalCharacterEval_characterRestrict]
  exact congrArg (fun χ => rationalCharacterEval χ s) (q.root_eq a)

/-- On the image of a point of the torus of the cover, the action is the pinned torus action
of the cover. -/
theorem ambientSteinbergTorusAction_map (r : SteinbergRank)
    (s : rationalPoints q.pinning.torus.toGrp) :
    ambientSteinbergTorusAction q (CD := CD) r
        (rationalPoints.map
          (CommGroupScheme.groupHom (q.torusIso.hom ≫ (coverChoice).scToTorus)) s) =
      pinnedSteinbergTorusAction q.pinning (D := CD) r s := by
  simp only [ambientSteinbergTorusAction, pinnedSteinbergTorusAction, MonoidHom.comp_apply,
    ambientTorusRootCharacters_map]

/-- For `c = α(t)`, the action sends `h_α(a)` to `(h_α(a) h_α(c) h_α(ac)⁻¹)⁻¹ h_α(a)`. -/
theorem ambientSteinbergTorusAction_torusWord (r : SteinbergRank)
    (t : rationalPoints p.torus.toGrp) (α : q.pinning.rootIndex) (a : kˣ) :
    ambientSteinbergTorusAction q (CD := CD) r t (SteinbergGroup.torusWord _ α a) =
      (SteinbergGroup.torusDefect _ α a (p.charEval (ambientRoot q α) t))⁻¹ *
        SteinbergGroup.torusWord _ α a := by
  rw [torusDefect_eq]
  simp only [ambientSteinbergTorusAction, MonoidHom.comp_apply,
    SteinbergGroup.characterAction_torusWord, ambientTorusRootCharacters_apply]
  rw [mul_comm (p.charEval (ambientRoot q α) t) a]
  group

/-- For `c = α(t)`, the action sends the torus defect `d_α(a,b)` to
`d_α(a,c)⁻¹ d_α(a,cb)`. -/
theorem ambientSteinbergTorusAction_torusDefect (r : SteinbergRank)
    (t : rationalPoints p.torus.toGrp) (α : q.pinning.rootIndex) (a b : kˣ) :
    ambientSteinbergTorusAction q (CD := CD) r t (SteinbergGroup.torusDefect _ α a b) =
      (SteinbergGroup.torusDefect _ α a (p.charEval (ambientRoot q α) t))⁻¹ *
        SteinbergGroup.torusDefect _ α a (p.charEval (ambientRoot q α) t * b) := by
  rw [torusDefect_eq, torusDefect_eq, torusDefect_eq]
  simp only [ambientSteinbergTorusAction, MonoidHom.comp_apply, map_mul, map_inv,
    SteinbergGroup.characterAction_torusWord, ambientTorusRootCharacters_apply]
  rw [mul_comm (p.charEval (ambientRoot q α) t) a,
    mul_left_comm (p.charEval (ambientRoot q α) t) a b]
  group

end Labelling

section Steinberg

variable {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k) (r : SteinbergRank)

/-- Torus defects lie in the kernel of the projection of the Steinberg group of the cover. -/
theorem torusDefect_mem_ker (α : q.pinning.rootIndex) (a b : kˣ) :
    SteinbergGroup.torusDefect (chevalleySteinbergData CD r) α a b ∈
      (pinnedSteinbergProjection q.pinning M r).ker := by
  have hα : SteinbergGroup.torusDefect (chevalleySteinbergData CD r) α a b ∈
      (SteinbergGroup.toTorusDefectQuotient (F := k) (chevalleySteinbergData CD r)).ker := by
    rw [SteinbergGroup.ker_toTorusDefectQuotient]
    exact Subgroup.subset_normalClosure
      (Set.mem_iUnion.2 ⟨α, Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, rfl⟩⟩⟩)
  rw [MonoidHom.mem_ker, ← pinnedTorusDefectProjection_comp q.pinning M r, MonoidHom.comp_apply,
    (MonoidHom.mem_ker).1 hα, map_one]

/-- The conjugation law for the ambient torus on the image in `G(k)` of a signed root point of
the cover, from the ambient equivariance of the root maps of the cover. -/
theorem derivedMap_pinnedSteinbergRoot (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u})
    (t : rationalPoints p.torus.toGrp) (a : q.pinning.rootIndex) (s : k) :
    rationalPoints.map p.inclusion t *
        rationalPoints.map (π ≫ d) (pinnedSteinbergRoot q.pinning M a s) *
        (rationalPoints.map p.inclusion t)⁻¹ =
      rationalPoints.map (π ≫ d)
        (pinnedSteinbergRoot q.pinning M a ((p.charEval (ambientRoot q a) t : k) * s)) := by
  let ε : k := ((CD.toChevalleyData.steinbergSign a : ℤ) : k)
  let x := q.pinning.chevalleyRootParametrization M a
  have he := hR k G D C p d π h q a x.hom x.torus_equivariant
    (Over.mk (𝟙 (Spec (CommRingCat.of k)))) t (LinkedRootParametrization.secMap k (ε * s))
  rw [LinkedRootParametrization.charValue_base,
    ← map_mul (LinkedRootParametrization.secMap k) _ (ε * s)] at he
  simp only [pinnedSteinbergRoot_eq_rationalPoint, rationalPoints.map_apply,
    SplitPinning.RootParametrization.rationalPoint, SplitPinning.RootParametrization.point]
  rw [mul_left_comm ε]
  simp only [Grp.comp_hom_hom, Category.assoc] at he ⊢
  exact he

/-- Hypotheses on the Steinberg projection used to build the root data. The projection to
`C(k)` is a universal central extension and the projection from the torus-defect quotient is
injective. The kernel homomorphism to `K₂(k)` sends each torus defect
`h_α(a) h_α(b) h_α(ab)⁻¹` to `{a, b} ^ Q(α^∨)` for the matched coroot `α^∨` of `G`. -/
structure KernelData (Q : WeylInvariantQuadraticForm p) where
  universal : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection q.pinning M r)
  symbol : (pinnedSteinbergProjection q.pinning M r).ker →* MilnorK2 k
  symbol_torusDefect (α : q.pinning.rootIndex) (a b : kˣ) :
    symbol ⟨_, torusDefect_mem_ker q M r α a b⟩ =
      MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))
  torusDefect_injective : Function.Injective (pinnedTorusDefectProjection q.pinning M r)

namespace KernelData

variable {q M r} {Q : WeylInvariantQuadraticForm p} (K : KernelData q M r Q)

/-- The Steinberg group of the cover as a central extension of `C(k)` by the kernel. -/
abbrev steinbergExtension :
    GroupExtension (pinnedSteinbergProjection q.pinning M r).ker
      (SteinbergGroup k (chevalleySteinbergData CD r)) (rationalPoints C) :=
  K.universal.isCentralExtension.toGroupExtension

theorem steinbergExtension_central :
    K.steinbergExtension.inl.range ≤ Subgroup.center _ :=
  IsCentralExtension.toGroupExtension_range_inl_le_center _

/-- The symbol homomorphism with values in the centre of `K₂(k)`. -/
def centerSymbol :
    (pinnedSteinbergProjection q.pinning M r).ker →* Subgroup.center (MilnorK2 k) :=
  K.symbol.codRestrict _ fun _ => Subgroup.mem_center_iff.2 fun _ => mul_comm _ _

/-- The pushout of the Steinberg group of the cover along the symbol homomorphism. -/
abbrev Cover :=
  CentralPushout K.steinbergExtension K.steinbergExtension_central K.centerSymbol

/-- The pushout as a central extension of `C(k)` by `K₂(k)`. -/
abbrev extension : GroupExtension (MilnorK2 k) K.Cover (rationalPoints C) :=
  centralPushoutExtension K.steinbergExtension K.steinbergExtension_central K.centerSymbol

/-- The map from the Steinberg group of the cover to the pushout. -/
abbrev fromSteinberg : SteinbergGroup k (chevalleySteinbergData CD r) →* K.Cover :=
  centralPushoutFromOld K.steinbergExtension K.steinbergExtension_central K.centerSymbol

/-- An element of the kernel goes to the image of its symbol. -/
theorem fromSteinberg_ker (z : (pinnedSteinbergProjection q.pinning M r).ker) :
    K.fromSteinberg z = K.extension.inl (K.symbol z) :=
  (DFunLike.congr_fun (centralPushout_agree K.steinbergExtension K.steinbergExtension_central
    K.centerSymbol) z).symm

theorem extension_rightHom_fromSteinberg (g : SteinbergGroup k (chevalleySteinbergData CD r)) :
    K.extension.rightHom (K.fromSteinberg g) = pinnedSteinbergProjection q.pinning M r g :=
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
element of the Steinberg group. -/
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
    (pinnedSteinbergProjection q.pinning M r).ker ≤
      Subgroup.closure (⋃ (α : q.pinning.rootIndex) (a : kˣ) (b : kˣ),
        {SteinbergGroup.torusDefect (chevalleySteinbergData CD r) α a b}) := by
  set Sd := ⋃ (α : q.pinning.rootIndex) (a : kˣ) (b : kˣ),
    {SteinbergGroup.torusDefect (chevalleySteinbergData CD r) α a b}
  have hSd : Sd ⊆ (pinnedSteinbergProjection q.pinning M r).ker := by
    simp only [Sd, Set.iUnion_subset_iff, Set.singleton_subset_iff]
    exact fun α a b => torusDefect_mem_ker q M r α a b
  have hcen : Subgroup.closure Sd ≤ Subgroup.center _ :=
    ((Subgroup.closure_le _).2 hSd).trans K.universal.isCentralExtension.2
  have := Subgroup.normal_of_le_center hcen
  intro z hz
  have h1 : SteinbergGroup.toTorusDefectQuotient (F := k) (chevalleySteinbergData CD r) z = 1 := by
    apply K.torusDefect_injective
    rw [map_one]
    have hz' := (MonoidHom.mem_ker).1 hz
    rwa [← pinnedTorusDefectProjection_comp q.pinning M r, MonoidHom.comp_apply] at hz'
  have h2 : z ∈ (SteinbergGroup.toTorusDefectQuotient (F := k)
      (chevalleySteinbergData CD r)).ker := h1
  rw [SteinbergGroup.ker_toTorusDefectQuotient] at h2
  exact Subgroup.normalClosure_le_normal Subgroup.subset_closure h2

/-- The ambient torus action preserves the kernel and the symbol homomorphism. -/
theorem torusAction_kernel (t : rationalPoints p.torus.toGrp)
    (z : SteinbergGroup k (chevalleySteinbergData CD r))
    (hz : z ∈ (pinnedSteinbergProjection q.pinning M r).ker) :
    ∃ hσ : ambientSteinbergTorusAction q r t z ∈ (pinnedSteinbergProjection q.pinning M r).ker,
      K.symbol ⟨_, hσ⟩ = K.symbol ⟨z, hz⟩ := by
  set κ := (pinnedSteinbergProjection q.pinning M r).ker
  set σ := ambientSteinbergTorusAction q (CD := CD) r t
  set Sd := ⋃ (α : q.pinning.rootIndex) (a : kˣ) (b : kˣ),
    {SteinbergGroup.torusDefect (chevalleySteinbergData CD r) α a b}
  have hKd : Subgroup.closure Sd ≤ κ := by
    rw [Subgroup.closure_le]
    simp only [Sd, Set.iUnion_subset_iff, Set.singleton_subset_iff]
    exact fun α a b => torusDefect_mem_ker q M r α a b
  have key : ∀ x (hx : x ∈ Subgroup.closure Sd),
      ∃ hσ : σ x ∈ κ, K.symbol ⟨σ x, hσ⟩ = K.symbol ⟨x, hKd hx⟩ := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      have hx' := hx
      simp only [Sd, Set.mem_iUnion, Set.mem_singleton_iff] at hx'
      obtain ⟨α, a, b, rfl⟩ := hx'
      set c := p.charEval (ambientRoot q α) t
      have e := ambientSteinbergTorusAction_torusDefect q (CD := CD) r t α a b
      have hm : σ (SteinbergGroup.torusDefect _ α a b) ∈ κ := by
        rw [e]
        exact κ.mul_mem (κ.inv_mem (torusDefect_mem_ker q M r α a c))
          (torusDefect_mem_ker q M r α a (c * b))
      refine ⟨hm, ?_⟩
      have e1 : (⟨σ (SteinbergGroup.torusDefect _ α a b), hm⟩ : κ) =
          (⟨_, torusDefect_mem_ker q M r α a c⟩ : κ)⁻¹ *
            ⟨_, torusDefect_mem_ker q M r α a (c * b)⟩ :=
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

/-- The image of `K₂(k)` commutes with the image of the twisted Steinberg group. -/
theorem torusEndomorphism_comm (t : rationalPoints p.torus.toGrp) (b : MilnorK2 k)
    (g : SteinbergGroup k (chevalleySteinbergData CD r)) :
    Commute (K.extension.inl b)
      ((K.fromSteinberg.comp (ambientSteinbergTorusAction q r t).toMonoidHom) g) :=
  centralPushout_commute _ _ _ b _

/-- The twisted map from the Steinberg group agrees with the symbol on the kernel. -/
theorem torusEndomorphism_agree (t : rationalPoints p.torus.toGrp) :
    K.extension.inl.comp ((Subgroup.center (MilnorK2 k)).subtype.comp K.centerSymbol) =
      (K.fromSteinberg.comp (ambientSteinbergTorusAction q r t).toMonoidHom).comp
        K.steinbergExtension.inl := by
  refine MonoidHom.ext fun z => ?_
  obtain ⟨hσ, e⟩ := K.torusAction_kernel t z z.2
  exact (congrArg K.extension.inl e).symm.trans (K.fromSteinberg_ker ⟨_, hσ⟩).symm

/-- The endomorphism of the pushout induced by a point of the ambient torus. -/
def torusEndomorphism (t : rationalPoints p.torus.toGrp) : K.Cover →* K.Cover :=
  centralPushoutLift K.steinbergExtension K.steinbergExtension_central K.centerSymbol
    K.extension.inl (K.fromSteinberg.comp (ambientSteinbergTorusAction q r t).toMonoidHom)
    (K.torusEndomorphism_comm t) (K.torusEndomorphism_agree t)

theorem torusEndomorphism_inl (t : rationalPoints p.torus.toGrp) (b : MilnorK2 k) :
    K.torusEndomorphism t (K.extension.inl b) = K.extension.inl b :=
  DFunLike.congr_fun (centralPushoutLift_comp_inl K.steinbergExtension
    K.steinbergExtension_central K.centerSymbol _ _ (K.torusEndomorphism_comm t)
    (K.torusEndomorphism_agree t)) b

theorem torusEndomorphism_fromSteinberg (t : rationalPoints p.torus.toGrp)
    (g : SteinbergGroup k (chevalleySteinbergData CD r)) :
    K.torusEndomorphism t (K.fromSteinberg g) =
      K.fromSteinberg (ambientSteinbergTorusAction q r t g) :=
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

/-- The action on the Steinberg group lifts conjugation in `G(k)`. -/
theorem derivedMap_torusAction (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u})
    (t : rationalPoints p.torus.toGrp) (g : SteinbergGroup k (chevalleySteinbergData CD r)) :
    SplitReductiveCoverAssembly.derivedMap (coverChoice)
        (pinnedSteinbergProjection q.pinning M r (ambientSteinbergTorusAction q r t g)) =
      rationalPoints.map p.inclusion t *
        SplitReductiveCoverAssembly.derivedMap (coverChoice)
          (pinnedSteinbergProjection q.pinning M r g) *
        (rationalPoints.map p.inclusion t)⁻¹ := by
  let F := (SplitReductiveCoverAssembly.derivedMap (coverChoice)).comp
    (pinnedSteinbergProjection q.pinning M r)
  have he : F.comp (ambientSteinbergTorusAction q r t).toMonoidHom =
      (MulAut.conj (rationalPoints.map p.inclusion t)).toMonoidHom.comp F := by
    refine SteinbergGroup.hom_ext _ fun a s => ?_
    simp only [F, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ambientSteinbergTorusAction_rootGenerator,
      MulAut.conj_apply]
    show rationalPoints.map (π ≫ d)
        (pinnedSteinbergProjection q.pinning M r (SteinbergGroup.rootGenerator _ a _)) =
      rationalPoints.map p.inclusion t *
        rationalPoints.map (π ≫ d)
          (pinnedSteinbergProjection q.pinning M r (SteinbergGroup.rootGenerator _ a s)) *
        (rationalPoints.map p.inclusion t)⁻¹
    rw [pinnedSteinbergProjection_rootGenerator, pinnedSteinbergProjection_rootGenerator]
    exact (derivedMap_pinnedSteinbergRoot q M hR t a s).symm
  exact DFunLike.congr_fun he g

include K in
/-- At the image of a point `s` of the preimage torus, the action on the Steinberg group is
conjugation by any element over `s`. -/
theorem torusAction_scToTorus
    (s : rationalPoints (CommGroupScheme.toGrp
      (AlgebraicFundamentalGroup.Choice.scTorus (coverChoice))))
    (g : SteinbergGroup k (chevalleySteinbergData CD r))
    (hg : pinnedSteinbergProjection q.pinning M r g =
      SplitCoverCorootComparison.scInclusion (p := p) (h := h) s) :
    ambientSteinbergTorusAction q r (SplitCoverCorootComparison.scToTorus (p := p) (h := h) s) =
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
  rw [h1, ambientSteinbergTorusAction_map,
    pinnedSteinbergTorusAction_eq_liftAut q.pinning M r K.universal s', ← h2, ← hg]
  exact (K.universal.liftAut_unique _ (MulAut.conj g) fun e => by
    simp only [MulAut.conj_apply, map_mul, map_inv]).symm

/-- The coefficient of the torus action on a lift, in the form produced by the torus
defects. -/
theorem actionCoefficient_eq (t : rationalPoints p.torus.toGrp) (i : q.pinning.base.support)
    (x : kˣ) :
    SplitCoverCorootComparison.actionCoefficient (Q := Q) q i t x =
      (MilnorK2.symbol k x (p.charEval (ambientRoot q i) t) ^
        Q.form (p.rootDatum.coroot (q.indexEquiv i)))⁻¹ := by
  rw [SplitCoverCorootComparison.actionCoefficient, ← inv_zpow, ← SteinbergSymbol.swap]
  rfl

/-- **The root data of the pushout.** The lifts are the images of the torus words of the simple
roots of the cover, and the ambient torus acts through its action on the Steinberg group. -/
def rootData (hR : SplitPinning.DerivedCoverRootEquivarianceStatement.{u}) :
    SplitCoverCorootComparison.RootData q K.extension Q where
  central := by
    rintro _ ⟨b, rfl⟩
    exact K.inl_mem_center b
  lift i x := K.fromSteinberg (SteinbergGroup.torusWord _ (i : q.pinning.rootIndex) x)
  lift_projects i x := by
    change pinnedSteinbergProjection q.pinning M r
      (SteinbergGroup.torusWord _ (i : q.pinning.rootIndex) x) = _
    rw [pinnedSteinbergProjection_torusWord, SplitCoverCorootComparison.scInclusion_scCoroot]
    simp only [SplitPinning.simpleCorootPoint, MonoidHom.comp_apply, rationalPoints.map_apply,
      MulEquiv.coe_toMonoidHom, SplitPinning.corootHom_hom_hom, Category.assoc]
  lift_mul i x y := by
    have hd := torusDefect_mem_ker q M r (i : q.pinning.rootIndex) x y
    have e : SteinbergGroup.torusWord (chevalleySteinbergData CD r) (i : q.pinning.rootIndex) x *
        SteinbergGroup.torusWord _ (i : q.pinning.rootIndex) y =
        SteinbergGroup.torusDefect _ (i : q.pinning.rootIndex) x y *
          SteinbergGroup.torusWord _ (i : q.pinning.rootIndex) (x * y) := by
      rw [torusDefect_eq, inv_mul_cancel_right]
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
      ambientSteinbergTorusAction_torusWord, map_mul, map_inv,
      K.fromSteinberg_ker ⟨_, torusDefect_mem_ker q M r (i : q.pinning.rootIndex) x _⟩,
      K.symbol_torusDefect, actionCoefficient_eq, map_inv]
  action_inner x s hx := by
    obtain ⟨b, g, rfl⟩ := K.exists_eq x
    have hg : pinnedSteinbergProjection q.pinning M r g =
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

end KernelData

end Steinberg

end Langlands.Covering.BrylinskiDeligne.SplitCoverSteinbergRootData
