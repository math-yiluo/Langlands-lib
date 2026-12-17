import Langlands.AlgebraicGeometry.StratifiedMonodromy
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers
import Langlands.AlgebraicGeometry.CurveNormalizationProof
import Langlands.AlgebraicGeometry.DiscreteValuationFibreIsomorphism
import Langlands.AlgebraicGeometry.ConnectedLocallyNoetherianDomainStalksIntegralProof
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.Topology.Dimension.SpecializingSurjection

/-! # The regular open of a marked family and its normalization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

universe u v
namespace Langlands.AlgebraicGeometry.StratifiedMonodromy

variable {X Y Z S A B T N : Scheme.{u}} {k : Type u} [Field k]

lemma finite_dim (f : Y ⟶ X) [IsFinite f] [Flat f] [Surjective f] :
    topologicalKrullDim Y = topologicalKrullDim X := by
  refine le_antisymm ?_ (topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
    f f.continuous f.surjective (.inr (Flat.generalizingMap f)))
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  apply Order.krullDim_le_of_strictMono f
  intro a b h
  refine ⟨(show b ⤳ a from h.le).map f.continuous, fun he => ?_⟩
  have heq := (show f b ⤳ f a from (show b ⤳ a from h.le).map f.continuous).antisymm he
  exact h.ne' (eq_of_specializes_of_base_eq_of_isIntegralHom f h.le heq.eq)

lemma reduced_dim (x : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 x]
    [GeometricallyConnected x] (q : Y ⟶ X) [IsFinite q] [Flat q] [Surjective q]
    (U : X.Opens) [Etale (q ∣_ U)] (hu : (U : Set X).Nonempty) :
    IsReduced Y ∧ topologicalKrullDim Y = 1 := by
  have : Smooth x := SmoothOfRelativeDimension.smooth 1 x
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton x
  have : IsNormal X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field x)
  have : IsIntegral X := connectedLocallyNoetherianDomainStalksIntegral X
    inferInstance inferInstance fun _ => inferInstance
  refine ⟨?_, by rw [finite_dim q, topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 x]; simp⟩
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : IsDominant U.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact U.isOpen.dense hu⟩
  have : IsSchemeTheoreticallyDominant U.ι := .of_isDominant _
  have : IsSchemeTheoreticallyDominant (q ⁻¹ᵁ U).ι :=
    .of_isPullback (isPullback_morphismRestrict q U)
  have : Smooth ((q ∣_ U) ≫ U.ι ≫ x) := inferInstance
  have : IsReduced (q ⁻¹ᵁ U).toScheme := by
    have := isNormal_of_isRegular _ (isRegular_of_smooth_over_field ((q ∣_ U) ≫ U.ι ≫ x))
    exact isReduced_of_isReduced_stalk _
  exact IsSchemeTheoreticallyDominant.isReduced (q ⁻¹ᵁ U).ι

lemma restrict_baseChange {q : Y ⟶ X} {q' : Z ⟶ T} {b : Z ⟶ Y} {t : T ⟶ X}
    (sq : IsPullback b q' q t) (U : X.Opens)
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange] (h : P (q ∣_ U)) :
    P (q' ∣_ t ⁻¹ᵁ U) := by
  have ht := (isPullback_morphismRestrict q' (t ⁻¹ᵁ U)).paste_vert sq.flip
  rw [← morphismRestrict_ι] at ht
  exact MorphismProperty.of_isPullback (ht.of_bot' (isPullback_morphismRestrict q U)).flip h

lemma cover_fiber {q : Y ⟶ X} [IsFinite q] [Flat q] [Surjective q]
    {x : X ⟶ A} [SmoothOfRelativeDimension 1 x] [GeometricallyConnected x]
    (U : X.Opens) [Etale (q ∣_ U)] (e : A ⟶ X) (he : e ≫ x = 𝟙 A)
    (hu : Set.range e ⊆ (U : Set X))
    {s : Spec (.of k) ⟶ A} {z : Z ⟶ Spec (.of k)} {b : Z ⟶ Y}
    (sq : IsPullback b z (q ≫ x) s) :
    IsReduced Z ∧ topologicalKrullDim Z = 1 := by
  let f := pullback.lift (b ≫ q) z (by rw [Category.assoc, sq.w] : (b ≫ q) ≫ x = z ≫ s)
  have hf : IsPullback b f q (pullback.fst x s) := by
    apply IsPullback.of_bot _ (pullback.lift_fst ..).symm (.of_hasPullback x s)
    rwa [show f ≫ pullback.snd x s = z from pullback.lift_snd ..]
  have : IsFinite f := MorphismProperty.of_isPullback hf inferInstance
  have : Flat f := MorphismProperty.of_isPullback hf inferInstance
  have : Surjective f := MorphismProperty.of_isPullback hf inferInstance
  have : Etale (f ∣_ (pullback.fst x s ⁻¹ᵁ U)) := restrict_baseChange hf U inferInstance
  apply reduced_dim (pullback.snd x s) f (pullback.fst x s ⁻¹ᵁ U)
  let m := pullback.lift (s ≫ e) (𝟙 _) (by simp [he] : (s ≫ e) ≫ x = 𝟙 _ ≫ s)
  refine ⟨m (IsLocalRing.closedPoint k), ?_⟩
  change (m ≫ pullback.fst x s) _ ∈ U
  rw [show m ≫ pullback.fst x s = _ from pullback.lift_fst ..]
  exact hu ⟨_, rfl⟩

variable {x : X ⟶ Spec (.of k)} {a : A ⟶ Spec (.of k)}
  {q : Y ⟶ pullback a x} {G : Type v} [Group G] (D : MarkedCoverFamily q G)
  {p : N ⟶ A} (M : EquivariantNormalizationFamily D.parameterAction p)

section Geometry
variable [SmoothOfRelativeDimension 1 x] [GeometricallyConnected x]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsFinite q] [Flat q] [Surjective q]
include D in
lemma reduced_family (hx : StacksIsProjective x) {n : Z ⟶ N} {t : Z ⟶ Y}
    (sq : IsPullback t n (q ≫ pullback.fst a x) p) : IsReducedCurveFamily n := by
  have : Smooth x := SmoothOfRelativeDimension.smooth 1 x
  have : IsNoetherian A := stacks_isNoetherian_of_locallyOfFiniteType a
  have := D.etale
  have hp := (Stacks.FiniteMorphismProjective.isProjective_of_isFinite q).comp (hx.pullback_fst a)
  refine ⟨hp.of_isPullback sq.flip, MorphismProperty.of_isPullback sq inferInstance, fun s => ?_⟩
  exact cover_fiber (q := q) D.regular (D.mark ≫ q) (by rw [Category.assoc, D.section_eq]) D.mem
    ((IsPullback.of_hasPullback n (N.fromSpecResidueField s)).paste_horiz sq)

end Geometry

lemma iso_normal (ξ : Z ⟶ Y) [IsNoetherian Y] [IsNormal Y] [IsNormal Z] [IsFinite ξ]
    (h : IsBirational ξ) : IsIso ξ := by
  have : IsReduced Y := isReduced_of_isReduced_stalk _
  have hc := (isCurveNormalization_iff ξ).2 ⟨inferInstance, inferInstance, h⟩
  obtain ⟨i, hi, _⟩ := hc.existsUnique_lift (𝟙 _) fun _ => Subtype.property _
  have uniq := hc.existsUnique_lift ξ fun η => h.bijOn.mapsTo η.property
  exact ⟨i, uniq.unique (by simp [hi]) (by simp), hi⟩

lemma iso_over_square (ξ : Z ⟶ Y) (y : Y ⟶ S) {t : T ⟶ S}
    {b : B ⟶ Y} {w : B ⟶ T} (sq : IsPullback b w y t)
    {i : X ⟶ Z} {g : X ⟶ B} (sq' : IsPullback i g ξ b) (hg : IsIso g) :
    IsIso ((Over.pullback t).map (Over.homMk ξ (by rfl) : Over.mk (ξ ≫ y) ⟶ Over.mk y)) := by
  let f : Over.mk (ξ ≫ y) ⟶ Over.mk y := Over.homMk ξ
  let F : pullback (ξ ≫ y) t ⟶ pullback y t := ((Over.pullback t).map f).left
  have hF : IsPullback (pullback.fst (ξ ≫ y) t) F ξ (pullback.fst y t) := by
    apply IsPullback.of_bot _ _ (.of_hasPullback y t)
    · rw [show F ≫ pullback.snd y t = pullback.snd (ξ ≫ y) t from pullback.lift_snd ..]
      exact .of_hasPullback _ _
    · exact (pullback.lift_fst ..).symm
  have hG := sq'.paste_vert sq
  have he : hG.isoPullback.hom ≫ F = g ≫ sq.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, ← hF.w, hG.isoPullback_hom_fst_assoc, Category.assoc,
        sq.isoPullback_hom_fst, sq'.w]
    · rw [Category.assoc, show F ≫ pullback.snd y t = pullback.snd (ξ ≫ y) t from pullback.lift_snd ..,
        hG.isoPullback_hom_snd, Category.assoc, sq.isoPullback_hom_snd]
  have : IsIso (hG.isoPullback.hom ≫ F) := by rw [he]; infer_instance
  have : IsIso F := IsIso.of_isIso_comp_left hG.isoPullback.hom F
  have : IsIso ((Over.forget _).map ((Over.pullback t).map f)) := ‹IsIso F›
  exact isIso_of_reflects_iso ((Over.pullback t).map f) (Over.forget _)

lemma norm_square (y : Y ⟶ S) (ξ : Z ⟶ Y) (t : T ⟶ S) :
    IsPullback (pullback.fst (ξ ≫ y) t) (normalizationBaseChange y ξ t) ξ (pullback.fst y t) := by
  apply IsPullback.of_bot _ _ (.of_hasPullback y t)
  · rw [show normalizationBaseChange y ξ t ≫ pullback.snd y t = _ from pullback.lift_snd ..]
    exact .of_hasPullback _ _
  · exact (pullback.lift_fst ..).symm

lemma smooth_open_iso (y : Y ⟶ S) (ξ : Z ⟶ Y) (hy : IsReducedCurveFamily y)
    (hξ : IsSimultaneousNormalization y ξ) (U : Y.Opens) [Smooth (U.ι ≫ y)] :
    IsIso (ξ ∣_ U) := by
  have hp := hξ.2.2.2.1
  have hs : Smooth ((ξ ∣_ U) ≫ U.ι ≫ y) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]; infer_instance
  let f := (Over.homMk (ξ ∣_ U) (by rfl) : Over.mk ((ξ ∣_ U) ≫ U.ι ≫ y) ⟶ Over.mk (U.ι ≫ y))
  have : LocallyOfFiniteType (Over.mk (U.ι ≫ y)).hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ y))
  have : Flat (Over.mk ((ξ ∣_ U) ≫ U.ι ≫ y)).hom := inferInstanceAs (Flat ((ξ ∣_ U) ≫ U.ι ≫ y))
  have : LocallyOfFinitePresentation (Over.mk ((ξ ∣_ U) ≫ U.ι ≫ y)).hom :=
    inferInstanceAs (LocallyOfFinitePresentation ((ξ ∣_ U) ≫ U.ι ≫ y))
  have : IsIso f := by
    apply isIso_of_residueField_fibres
    suffices aux : ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ S),
        IsIso ((Over.pullback t).map f) from fun s => aux _ (S.fromSpecResidueField s)
    intro K _ t
    let r := pullback.fst y t
    let V := r ⁻¹ᵁ U
    let η := normalizationBaseChange y ξ t
    have h := simultaneousNormalizationFibers S Y Z y ξ hy hξ
    have : IsFinite ξ := h.1
    have : IsFinite η := MorphismProperty.of_isPullback (norm_square y ξ t) h.1
    have ht := (isPullback_morphismRestrict r U).paste_vert (.of_hasPullback y t)
    have ht' := (isPullback_morphismRestrict η V).paste_vert (norm_square y ξ t).flip
    rw [← morphismRestrict_ι] at ht'
    have hj := ht'.of_bot' (isPullback_morphismRestrict ξ U)
    have : Smooth (V.ι ≫ pullback.snd y t) := MorphismProperty.of_isPullback ht inferInstance
    have : IsNormal V.toScheme := isNormal_of_isRegular _
      (isRegular_of_smooth_over_field (V.ι ≫ pullback.snd y t))
    have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian
      (V.ι ≫ pullback.snd y t)
    have : IsProper (pullback.snd y t) := by
      have := hy.1.isProper
      infer_instance
    have : IsNoetherian (pullback y t) := stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd y t)
    have : IsNoetherian V.toScheme := stacks_isNoetherian_of_locallyOfFiniteType V.ι
    have : Smooth (η ≫ pullback.snd y t) := (h.2.1 _ t).2.2.2.1
    have : IsNormal (η ⁻¹ᵁ V).toScheme := isNormal_of_isRegular _
      (isRegular_of_smooth_over_field ((η ⁻¹ᵁ V).ι ≫ η ≫ pullback.snd y t))
    exact iso_over_square _ _ ht hj.flip (iso_normal (η ∣_ V) ((h.2.1 _ t).2.1.morphismRestrict V))
  exact inferInstanceAs (IsIso ((Over.forget S).map f))



lemma lift_unique (ξ : Z ⟶ Y) (U : Y.Opens) [IsIso (ξ ∣_ U)] (e : S ⟶ Y)
    (he : Set.range e ⊆ (U : Set Y)) : ∃! f : S ⟶ Z, f ≫ ξ = e := by
  let m := IsOpenImmersion.lift U.ι e (by rwa [Scheme.Opens.range_ι])
  have hm : m ≫ U.ι = e := IsOpenImmersion.lift_fac ..
  have sq := isPullback_morphismRestrict ξ U
  refine ⟨(m ≫ inv (ξ ∣_ U)) ≫ (ξ ⁻¹ᵁ U).ι, ?_, fun f hf => ?_⟩
  · dsimp only
    rw [Category.assoc, ← sq.w, Category.assoc, IsIso.inv_hom_id_assoc, hm]
  · have hh : m ≫ U.ι = f ≫ ξ := hm.trans hf.symm
    have h : sq.lift m f hh = m ≫ inv (ξ ∣_ U) := by
      rw [← cancel_mono (ξ ∣_ U), sq.lift_fst, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← h, sq.lift_snd]

lemma smooth_regular [SmoothOfRelativeDimension 1 x] :
    Smooth ((q ⁻¹ᵁ D.regular).ι ≫ q ≫ pullback.fst a x) := by
  have := D.etale
  have := SmoothOfRelativeDimension.smooth 1 x
  rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  infer_instance

variable [SmoothOfRelativeDimension 1 x] [GeometricallyConnected x]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsFinite q] [Flat q] [Surjective q]

lemma regular_iso (hx : StacksIsProjective x) :
    IsIso (M.family.ξ ∣_ (pullback.fst (q ≫ pullback.fst a x) p ⁻¹ᵁ (q ⁻¹ᵁ D.regular))) := by
  have sq := (isPullback_morphismRestrict (pullback.fst (q ≫ pullback.fst a x) p)
    (q ⁻¹ᵁ D.regular)).paste_vert (.of_hasPullback _ _)
  have := MorphismProperty.of_isPullback (P := @Smooth) sq (smooth_regular D)
  exact smooth_open_iso _ _ (reduced_family D hx (.of_hasPullback _ _)) M.family.normalization _

lemma existsUnique_lift (hx : StacksIsProjective x) :
    ∃! b : N ⟶ M.family.Z, D.IsLift M b := by
  let y := q ≫ pullback.fst a x
  have hs : D.mark ≫ y = 𝟙 _ := D.section_eq
  let e := pullback.lift (p ≫ D.mark) (𝟙 _) (by simp [hs] : (p ≫ D.mark) ≫ y = 𝟙 _ ≫ p)
  have hu : Set.range e ⊆ ((pullback.fst y p ⁻¹ᵁ (q ⁻¹ᵁ D.regular)) : Set ↥(pullback y p)) := by
    rintro _ ⟨n, rfl⟩
    change q ((e ≫ pullback.fst y p) n) ∈ D.regular
    rw [show e ≫ pullback.fst y p = p ≫ D.mark from pullback.lift_fst ..]
    exact D.mem ⟨_, rfl⟩
  have := regular_iso D M hx
  obtain ⟨b, hb, hb'⟩ := lift_unique M.family.ξ _ e hu
  refine ⟨b, ⟨?_, ?_⟩, fun c hc => hb' c ?_⟩
  · unfold NormalizationFamily.proj
    rw [← Category.assoc, hb]; exact pullback.lift_snd ..
  · unfold NormalizationFamily.toFamily
    rw [← Category.assoc, hb]; exact pullback.lift_fst ..
  · apply pullback.hom_ext
    · rw [Category.assoc, show e ≫ pullback.fst y p = p ≫ D.mark from pullback.lift_fst ..]
      exact hc.2
    · rw [Category.assoc, show e ≫ pullback.snd y p = 𝟙 _ from pullback.lift_snd ..]
      exact hc.1

end Langlands.AlgebraicGeometry.StratifiedMonodromy

