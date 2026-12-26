import Langlands.Ngo.Hitchin.DiscNormalization
import Langlands.Ngo.Hitchin.FramedValue
import Langlands.Ngo.Hitchin.FramedPresentation
import Langlands.Ngo.Hitchin.NormalizedAction
import Langlands.AlgebraicGeometry.AlgebraicSpace.FieldPointEtaleLift

/-! # Proof of the presentation of the normalized split cameral cover over a formal disc -/

noncomputable section
universe u v w e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open CommRingCat (ofHom)

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace DiscNormalizationProof

section Generic

/-- Finitely or infinitely many open immersions with pairwise disjoint ranges covering the
target present it as their coproduct. -/
lemma isIso_sigmaDesc_of_cover {ι : Type u} {Y : Scheme.{u}} {V : ι → Scheme.{u}}
    (c : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (c i)]
    (hd : Pairwise (Function.onFun Disjoint fun i => Set.range (c i)))
    (hc : ∀ z, ∃ i, z ∈ Set.range (c i)) : IsIso (Sigma.desc c) := by
  have : IsOpenImmersion (Sigma.desc c) := isOpenImmersion_sigmaDesc _ _ hd
  apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
  refine ⟨this, ⟨fun z => ?_⟩⟩
  obtain ⟨i, x, hx⟩ := hc z
  exact ⟨Sigma.ι V i x, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hx]⟩

/-- The range of the base change of an open immersion is the preimage of its range. -/
lemma range_of_isPullback {P Y Z T : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Z} {c : Y ⟶ T}
    {d : Z ⟶ T} (h : IsPullback a b c d) [IsOpenImmersion d] :
    Set.range a = c ⁻¹' Set.range d := by
  rw [← h.isoPullback_hom_fst]
  change Set.range (pullback.fst c d ∘ h.isoPullback.hom) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ]
  exact IsOpenImmersion.range_pullbackFst _ _

/-- Pulling back a decomposition by open immersions with disjoint covering ranges gives again
such a decomposition. -/
lemma isIso_sigmaDesc_of_isPullback {ι : Type u} {Q Y : Scheme.{u}} {U V : ι → Scheme.{u}}
    (σ : ∀ i, U i ⟶ Q) [∀ i, IsOpenImmersion (σ i)]
    (hd : Pairwise (Function.onFun Disjoint fun i => Set.range (σ i)))
    (hc : ∀ z, ∃ i, z ∈ Set.range (σ i)) (Φ : Y ⟶ Q) (c : ∀ i, V i ⟶ Y)
    (q : ∀ i, V i ⟶ U i) (h : ∀ i, IsPullback (c i) (q i) Φ (σ i)) :
    IsIso (Sigma.desc c) := by
  have (i : ι) : IsOpenImmersion (c i) := MorphismProperty.of_isPullback (h i).flip inferInstance
  have hr (i : ι) : Set.range (c i) = Φ ⁻¹' Set.range (σ i) := range_of_isPullback (h i)
  apply isIso_sigmaDesc_of_cover
  · intro i j hij
    change Disjoint (Set.range (c i)) (Set.range (c j))
    rw [hr, hr]
    exact (hd hij).preimage Φ
  · intro z
    obtain ⟨i, hi⟩ := hc (Φ z)
    exact ⟨i, by rw [hr]; exact hi⟩

/-- A section of a separated morphism is a closed immersion. -/
lemma isClosedImmersion_of_section {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsSeparated g] (σ : Z ⟶ Y)
    (h : σ ≫ g = 𝟙 Z) : IsClosedImmersion σ := by
  have : IsClosedImmersion (σ ≫ g) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp σ g

/-- Two sections of a separated étale morphism over a connected base whose ranges meet are
equal. -/
lemma section_eq_of_range_meet {U Q : Scheme.{u}} [PreconnectedSpace U] (g : Q ⟶ U) [Etale g]
    [IsSeparated g] (σ σ' : U ⟶ Q) (h : σ ≫ g = 𝟙 U) (h' : σ' ≫ g = 𝟙 U)
    (hm : (Set.range σ ∩ Set.range σ').Nonempty) : σ = σ' := by
  have := Langlands.AlgebraicGeometry.AlgebraicSpace.FieldPointEtaleLift.isOpenImmersion_of_section g σ' h'
  have := isClosedImmersion_of_section g σ' h'
  have hcl : IsClopen (Set.range σ') :=
    ⟨σ'.isClosedEmbedding.isClosed_range, σ'.isOpenEmbedding.isOpen_range⟩
  have hsub : Set.range σ ⊆ Set.range σ' :=
    (isPreconnected_range σ.continuous).subset_isClopen hcl hm
  have hl : IsOpenImmersion.lift σ' σ hsub ≫ σ' = σ := IsOpenImmersion.lift_fac _ _ _
  have h1 : IsOpenImmersion.lift σ' σ hsub = 𝟙 U := by
    have e := congrArg (· ≫ g) hl
    simp only [Category.assoc, h, h', Category.comp_id] at e
    exact e
  rw [← hl, h1, Category.id_comp]

end Generic

section DiscSections

variable {B : Scheme.{u}} {X : Over B} {P : Over X.left} {H : GroupScheme X.left}
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  (F : DeckSections P H φ) {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
  (b : Spec (.of (PowerSeries k)) ⟶ (family X (Over.mk s)).left)
  (d : Spec (.of (PowerSeries k)) ⟶ (splittingCover X P (Over.mk s)).left)
  (hd : d ≫ (splittingCover X P (Over.mk s)).hom = b)

/-- The deck translate of a lift `d` of `b` to the splitting cover, as a section of the
splitting cover pulled back along `b`. -/
def discSection (θ : D) :
    Spec (.of (PowerSeries k)) ⟶ pullback (splittingCover X P (Over.mk s)).hom b :=
  pullback.lift (d ≫ FramedFibre.translation X F (Over.mk s) θ) (𝟙 _)
    (by rw [Category.assoc, FramedFibre.translation_base, hd, Category.id_comp])

@[reassoc (attr := simp)]
lemma discSection_fst (θ : D) :
    discSection F b d hd θ ≫ pullback.fst _ _ = d ≫ FramedFibre.translation X F (Over.mk s) θ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma discSection_snd (θ : D) : discSection F b d hd θ ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

instance [Etale P.hom] : Etale (pullback.snd (splittingCover X P (Over.mk s)).hom b) := by
  have : Etale (splittingCover X P (Over.mk s)).hom :=
    inferInstanceAs (Etale (pullback.snd P.hom (family X (Over.mk s)).hom))
  infer_instance

instance [IsFinite P.hom] : IsFinite (pullback.snd (splittingCover X P (Over.mk s)).hom b) := by
  have : IsFinite (splittingCover X P (Over.mk s)).hom :=
    inferInstanceAs (IsFinite (pullback.snd P.hom (family X (Over.mk s)).hom))
  infer_instance

lemma isOpenImmersion_discSection [Etale P.hom] (θ : D) :
    IsOpenImmersion (discSection F b d hd θ) :=
  Langlands.AlgebraicGeometry.AlgebraicSpace.FieldPointEtaleLift.isOpenImmersion_of_section _ _ (discSection_snd F b d hd θ)

/-- Over an algebraically closed field, distinct deck translates of a lift give disjoint
sections. -/
lemma eq_of_discSection_meet [IsAlgClosed k] [Etale P.hom] [IsFinite P.hom]
    (hF : F.IsSplitting) {θ θ' : D}
    (h : (Set.range (discSection F b d hd θ) ∩ Set.range (discSection F b d hd θ')).Nonempty) :
    θ = θ' := by
  have hs := section_eq_of_range_meet (pullback.snd _ b) _ _ (discSection_snd F b d hd θ)
    (discSection_snd F b d hd θ') h
  let c : Spec (.of k) ⟶ Spec (.of (PowerSeries k)) :=
    Spec.map (ofHom (PowerSeries.constantCoeff (R := k)))
  have h2 := congrArg (fun g => c ≫ g ≫ pullback.fst _ b ≫
    pullback.fst P.hom (family X (Over.mk s)).hom) hs
  simp only [discSection_fst_assoc, FramedFibre.translation_frame] at h2
  let z : Spec (.of k) ⟶ X.left := c ≫ d ≫ pullback.fst P.hom (family X (Over.mk s)).hom ≫ P.hom
  let q : Over.mk z ⟶ P := Over.homMk (c ≫ d ≫ pullback.fst P.hom (family X (Over.mk s)).hom)
    (by simp [z])
  obtain ⟨d₀, -, hu⟩ := (hF k z).1 q (q ≫ (F.deck θ).asIso.hom)
  have e₁ := hu θ rfl
  have e₂ := hu θ' (by
    ext
    simp only [Over.comp_left, q, Over.homMk_left, Category.assoc]
    exact h2)
  exact e₁.trans e₂.symm

/-- Over an algebraically closed field, every point of the pulled back splitting cover lies on
a deck translate of the lift. -/
lemma exists_discSection_mem (hF : F.IsSplitting)
    (x : ↥(Limits.pullback (C := Scheme.{u}) (splittingCover X P (Over.mk s)).hom b)) :
    ∃ θ, x ∈ Set.range (discSection F b d hd θ) := by
  let Q := pullback (splittingCover X P (Over.mk s)).hom b
  let K := AlgebraicClosure (Q.residueField x)
  let g : Spec (.of K) ⟶ Q :=
    Spec.map (ofHom (algebraMap (Q.residueField x) K)) ≫ Q.fromSpecResidueField x
  let z : Spec (.of K) ⟶ X.left := g ≫ pullback.snd _ b ≫ b ≫ (family X (Over.mk s)).hom
  let q₁ : Over.mk z ⟶ P :=
    Over.homMk (g ≫ pullback.snd _ b ≫ d ≫ pullback.fst P.hom (family X (Over.mk s)).hom) (by
      simp only [Over.mk_hom, Category.assoc, z]
      rw [pullback.condition]
      have hd' : d ≫ pullback.snd P.hom (family X (Over.mk s)).hom = b := hd
      rw [reassoc_of% hd'])
  let q₂ : Over.mk z ⟶ P :=
    Over.homMk (g ≫ pullback.fst _ b ≫ pullback.fst P.hom (family X (Over.mk s)).hom) (by
      simp only [Over.mk_hom, Category.assoc, z]
      rw [pullback.condition, ← pullback.condition_assoc]
      rfl)
  obtain ⟨θ, hθ, -⟩ := (hF K z).1 q₁ q₂
  have hθ' := congrArg (fun m => m.left) hθ
  simp only [Over.comp_left, q₁, q₂, Over.homMk_left, Category.assoc] at hθ'
  have hg : (g ≫ pullback.snd _ b) ≫ discSection F b d hd θ = g := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, discSection_fst_assoc, FramedFibre.translation_frame]
        exact hθ'.symm
      · simp only [Category.assoc, discSection_fst_assoc]
        rw [show FramedFibre.translation X F (Over.mk s) θ ≫
            pullback.snd P.hom (family X (Over.mk s)).hom =
            pullback.snd P.hom (family X (Over.mk s)).hom from
          FramedFibre.translation_base X F (Over.mk s) θ]
        rw [show d ≫ pullback.snd P.hom (family X (Over.mk s)).hom = b from hd]
        rw [← pullback.condition]
        rfl
    · rw [Category.assoc, discSection_snd, Category.comp_id]
  refine ⟨θ, (g ≫ pullback.snd _ b) (IsLocalRing.closedPoint K), ?_⟩
  rw [← Scheme.Hom.comp_apply, hg]
  exact Scheme.fromSpecResidueField_apply x _

include b d hd in
/-- The deck group acting on a finite splitting cover over a geometric disc is finite. -/
lemma finite_of_discSection [IsAlgClosed k] [Etale P.hom] [IsFinite P.hom]
    (hF : F.IsSplitting) : Finite D := by
  have := isAffine_of_isAffineHom (pullback.snd (splittingCover X P (Over.mk s)).hom b)
  have := fun θ => isOpenImmersion_discSection F b d hd θ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun θ => Set.range (discSection F b d hd θ))
    (fun θ => (discSection F b d hd θ).isOpenEmbedding.isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr (exists_discSection_mem F b d hd hF x))
  have hsub : (Set.univ : Set D) ⊆ t := by
    intro θ _
    let x := discSection F b d hd θ (IsLocalRing.closedPoint (PowerSeries k))
    obtain ⟨θ', hθ', hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    have := eq_of_discSection_meet F b d hd hF ⟨x, ⟨_, rfl⟩, hx⟩
    rw [this]
    exact hθ'
  exact Set.finite_univ_iff.mp (t.finite_toSet.subset hsub)

end DiscSections

end DiscNormalizationProof

open DiscNormalizationProof SemidirectProduct Langlands.AlgebraicGeometry in
/-- The deck translates of the normalized cameral disc present the normalized split cameral
cover over the formal disc. The representatives `(1, θ)` index the cosets of `W` in `W ⋊ D`. -/
theorem discNormalization : SplitComponent.DiscNormalizationStatement.{u, w, e} := by
  intro k₀ _ X T C P H D _ Λ _ M N _ _ _ _ _ _ R _ β δ π F α hπ k _ _ hk s a t r L A
    _ _ _ _ _ _ _ hF d γ hγ _ S p Z i f₀ y hy hyw
  -- The lift of the disc to the splitting cover determined by `f₀`.
  have hP : f₀.left ≫ P.hom = d.map ≫ (family X (Over.mk s)).hom := by
    rw [Over.w f₀]
    change (d.map ≫ a.left) ≫ C.hom = _
    rw [Category.assoc, Over.w a]
  let d' : Spec (.of (PowerSeries k)) ⟶ (splittingCover X P (Over.mk s)).left :=
    pullback.lift f₀.left d.map hP
  have hd'₁ : d' ≫ pullback.fst P.hom (family X (Over.mk s)).hom = f₀.left :=
    pullback.lift_fst _ _ _
  have hd'₂ : d' ≫ (splittingCover X P (Over.mk s)).hom = d.map := pullback.lift_snd _ _ _
  -- The cameral model as a cartesian square over the lift.
  have hc := (splitCameral_isPullback X P π a).paste_horiz (cameral_isPullback X π a)
  have hw : y.left ≫ π.left = (p ≫ d') ≫ (splittingCover X P (Over.mk s)).hom ≫ a.left := by
    rw [Category.assoc p d', ← Category.assoc d', hd'₂]
    exact hy.w
  let fY := hc.lift y.left (p ≫ d') hw
  have hfY₁ : fY ≫ (splitCameralFst X P π a ≫ cameralLift X π a) = y.left := hc.lift_fst _ _ _
  have hfY₂ : fY ≫ splitCameralSnd X P π a = p ≫ d' := hc.lift_snd _ _ _
  have sq : IsPullback fY p (splitCameralSnd X P π a) d' := by
    apply IsPullback.of_right _ hfY₂ hc
    rw [hfY₁, ← Category.assoc, hd'₂]
    exact hy
  -- The actions on the split cameral cover and on its normalization.
  let ρ := underlyingAction (splitCameralAction X a π F α hπ)
  let σ := underlyingAction A.τ
  have hσ : ∀ g, (σ g).asIso.hom ≫ A.ν = A.ν ≫ (ρ g).asIso.hom := fun g => A.comm g
  have act_snd (g : SemidirectProduct R.weylGroup D (weylAction δ)) :
      (ρ g).asIso.hom ≫ splitCameralSnd X P π a =
        splitCameralSnd X P π a ≫ FramedFibre.translation X F (Over.mk s) g.right :=
    congrArg (fun f => f.left)
      ((F.pullback (family X (Over.mk s)).hom).transform_snd (cameralAction X a α π hπ) g)
  have hcam (w : R.weylGroup) :
      Spec.map (ofHom (Local.cameralAction γ w⁻¹).toRingHom) ≫ p = p := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext (Local.cameralAction γ w⁻¹).commutes))
  have hfw : ∀ w : R.weylGroup, fY ≫ (ρ (inl w)).asIso.hom =
      Defect.Affine.specMap (Local.cameralAction γ w⁻¹).toRingHom ≫ fY := by
    intro w
    apply hc.hom_ext
    · obtain ⟨l, h₁, h₂, h₃⟩ := SplitCameralPairProof.act_toral X π F α hπ a (inl w)
      change l ≫ _ = SplitCameralPairProof.frame X P π a ≫ (F.deck 1).asIso.hom.left ≫
        (F.coord w).left at h₁
      rw [map_one] at h₁
      change l ≫ _ = SplitCameralPairProof.frame X P π a ≫ 𝟙 _ ≫ (F.coord w).left at h₁
      rw [Category.id_comp] at h₁
      have h₃' : (ρ (inl w)).asIso.hom ≫ splitCameralFst X P π a ≫ cameralLift X π a =
          l ≫ α.hom.left := h₃
      have he : fY ≫ l = (CartesianMonoidalCategory.lift (i ≫ f₀ ≫ F.coord w) y).left := by
        apply pullback.hom_ext
        · rw [Category.assoc, h₁, SplitCameralPairProof.frame]
          simp only [Category.assoc]
          rw [reassoc_of% hfY₂, reassoc_of% hd'₁]
          exact (congrArg (fun m => m.left)
            (CartesianMonoidalCategory.lift_fst (i ≫ f₀ ≫ F.coord w) y)).symm
        · rw [Category.assoc, h₂, SplitCameralPairProof.toral, hfY₁]
          exact (congrArg (fun m => m.left)
            (CartesianMonoidalCategory.lift_snd (i ≫ f₀ ≫ F.coord w) y)).symm
      calc (fY ≫ (ρ (inl w)).asIso.hom) ≫ (splitCameralFst X P π a ≫ cameralLift X π a)
          = fY ≫ l ≫ α.hom.left := by rw [Category.assoc, h₃']
        _ = (α.act (i ≫ f₀ ≫ F.coord w) y).left := by
          rw [← Category.assoc, he]
          try rfl
        _ = _ := by
          rw [← hyw w, Category.assoc, hfY₁]
    · simp only [Category.assoc, act_snd, SemidirectProduct.right_inl,
        FramedFibre.translation_one, Category.comp_id, hfY₂, Defect.Affine.specMap]
      rw [← Category.assoc, hcam]
  -- The completion, finiteness, Noetherian and dimension hypotheses on the splitting cover.
  have : IsFinite (splitCameralSnd X P π a) := MorphismProperty.of_isPullback hc inferInstance
  have : QuasiCompact (FramedFibre.curveMap X P s) := by
    unfold FramedFibre.curveMap
    infer_instance
  have : SmoothOfRelativeDimension 1 (FramedFibre.curveMap X P s) := FramedFibre.curveMap_smooth
  have : Smooth (FramedFibre.curveMap X P s) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNoetherian (splittingCover X P (Over.mk s)).left :=
    stacks_isNoetherian_of_locallyOfFiniteType (FramedFibre.curveMap X P s)
  have hdim : topologicalKrullDim (splittingCover X P (Over.mk s)).left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
      (FramedFibre.curveMap X P s) 1
  have hcomp := FormalDisc.completion_of_projected_disc (FramedFibre.curveMap X P s) d'
    (by rw [FramedFibre.curveMap, ← Category.assoc, hd'₂]; exact d.over)
    d.map (d.isClosedImmersion 2) (RingHom.id k) (splittingCover X P (Over.mk s)).hom
    (by
      have h : PowerSeries.map (RingHom.id k) = RingHom.id (PowerSeries k) :=
        RingHom.ext fun x => by simp
      rw [hd'₂, h]
      simp)
  -- The normalization square over the lift.
  obtain ⟨pZ, hpZ, hpw⟩ := lift_completed_cameral β hk (splitCameralSnd X P π a) A.normal hdim
    ρ σ hσ γ hγ d' hcomp fY sq hfw
  have hq : Local.cameralNormalizationMap γ ≫ p =
      Spec.map (ofHom (algebraMap (PowerSeries k) (Local.normalizedCameral γ))) := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext (Local.normalizationMap γ).commutes))
  have hX : (splitCameralCover X P π a).hom =
      splitCameralSnd X P π a ≫ (splittingCover X P (Over.mk s)).hom :=
    (splitCameral_isPullback X P π a).w
  have hf : pZ ≫ A.ν ≫ (splitCameralCover X P π a).hom =
      Spec.map (ofHom (algebraMap (PowerSeries k) (Local.normalizedCameral γ))) ≫ d.map := by
    rw [hX, ← Category.assoc pZ, hpZ.w, Category.assoc, reassoc_of% hfY₂, hd'₂,
      ← Category.assoc, hq]
  have hfρ : ∀ w : R.weylGroup, pZ ≫ (A.τ (inl w)⁻¹).asIso.hom.left =
      Spec.map (ofHom (Local.normalizedAction γ w).toRingHom) ≫ pZ := by
    intro w
    have h := hpw w⁻¹
    rw [inv_inv] at h
    rw [show (inl w)⁻¹ = (inl w⁻¹ : SemidirectProduct R.weylGroup D (weylAction δ)) from
      (map_inv inl w).symm]
    exact h
  have hco₁ : pZ ≫ A.ν ≫ splitCameralFst X P π a ≫ cameralLift X π a =
      Local.cameralNormalizationMap γ ≫ y.left := by
    rw [← Category.assoc pZ, hpZ.w, Category.assoc, hfY₁]
  have hco₂ : pZ ≫ A.ν ≫ splitCameralSnd X P π a ≫
      pullback.fst P.hom (family X (Over.mk s)).hom =
      Local.cameralNormalizationMap γ ≫ p ≫ f₀.left := by
    rw [← Category.assoc pZ, hpZ.w, Category.assoc, reassoc_of% hfY₂, hd'₁]
  refine ⟨pZ, hf, hfρ, ?_, hco₁, hco₂⟩
  -- The induced presentation, indexed by the finite deck group.
  have : Finite D := finite_of_discSection F d.map d' hd'₂ hF
  let n := Nat.card D
  let e : ULift.{u} (Fin n) ≃ D := Equiv.ulift.trans (Finite.equivFin D).symm
  refine ⟨ULift.{u} (Fin n), inferInstance, fun j => inr (e j), ?_, ?_⟩
  · intro g
    refine ⟨e.symm g.right, (weylAction δ g.right)⁻¹ g.left, ?_⟩
    ext <;> simp
  have hσo : ∀ j : ULift.{u} (Fin n), IsOpenImmersion (discSection F d.map d' hd'₂ (e j)) :=
    fun j => isOpenImmersion_discSection F d.map d' hd'₂ (e j)
  let Φ : pullback (A.ν ≫ (splitCameralCover X P π a).hom) d.map ⟶
      pullback (splittingCover X P (Over.mk s)).hom d.map :=
    pullback.map _ _ _ _ (A.ν ≫ splitCameralSnd X P π a) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Category.assoc, ← hX]) (by rw [Category.comp_id, Category.id_comp])
  have hΦ₁ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ A.ν ≫ splitCameralSnd X P π a :=
    pullback.lift_fst _ _ _
  have hΦ₂ : Φ ≫ pullback.snd _ _ = pullback.snd _ _ := by
    rw [show Φ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ 𝟙 _ from pullback.lift_snd _ _ _,
      Category.comp_id]
  have hR : IsPullback (pullback.fst (A.ν ≫ (splitCameralCover X P π a).hom) d.map) Φ
      (A.ν ≫ splitCameralSnd X P π a)
      (pullback.fst (splittingCover X P (Over.mk s)).hom d.map) := by
    refine IsPullback.of_bot ?_ hΦ₁.symm (IsPullback.of_hasPullback _ _)
    rw [hΦ₂, Category.assoc, ← hX]
    exact IsPullback.of_hasPullback _ _
  refine isIso_sigmaDesc_of_isPullback (fun j => discSection F d.map d' hd'₂ (e j)) ?_ ?_ Φ _
    (fun _ => Spec.map (ofHom (algebraMap (PowerSeries k) (Local.normalizedCameral γ)))) ?_
  · intro j j' hjj'
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    exact hjj' (e.injective
      (eq_of_discSection_meet F d.map d' hd'₂ hF (Set.nonempty_iff_ne_empty.mpr hne)))
  · intro z
    obtain ⟨θ, hθ⟩ := exists_discSection_mem F d.map d' hd'₂ hF z
    exact ⟨e.symm θ, by rw [Equiv.apply_symm_apply]; exact hθ⟩
  · intro j
    have hcomm : (σ (inr (e j))).asIso.hom ≫ A.ν ≫ splitCameralSnd X P π a =
        (A.ν ≫ splitCameralSnd X P π a) ≫ FramedFibre.translation X F (Over.mk s) (e j) := by
      rw [← Category.assoc, hσ, Category.assoc, act_snd, SemidirectProduct.right_inr]
      simp only [Category.assoc]
    have hO := (hpZ.paste_vert sq).paste_horiz (IsPullback.of_horiz_isIso ⟨hcomm⟩)
    rw [hq] at hO
    refine IsPullback.of_right ?_ ?_ hR
    · rw [coverLift_fst, discSection_fst]
      exact hO
    · apply pullback.hom_ext
      · simp only [Category.assoc, hΦ₁, coverLift_fst_assoc, discSection_fst]
        have h := hO.w
        simp only [Category.assoc] at h
        exact h
      · rw [Category.assoc, hΦ₂, coverLift_snd, Category.assoc, discSection_snd,
          Category.comp_id]

end Langlands.Ngo.Hitchin
