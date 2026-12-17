import Langlands.AlgebraicGeometry.StratifiedMonodromyTests

/-! # Inertia tests on the normalized rational fibres -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

universe u v
namespace Langlands.AlgebraicGeometry.StratifiedMonodromy

variable {X Y Z E H S A B T N C : Scheme.{u}} {k : Type u} [Field k]
  {G : Type v} [Group G]

lemma dense_cover {π : C ⟶ X} [IsLocallyNoetherian X] [IrreducibleSpace X]
    {η : C ⟶ Z} (hη : IsBirational η) {q' : Z ⟶ X} [Flat q'] (hπ : η ≫ q' = π)
    (U : X.Opens) (hu : (U : Set X).Nonempty) : Dense (π ⁻¹' (U : Set X)) := by
  apply (dense_iff_closure_eq.mpr genericPoints.closure).mono
  intro z hz
  rw [Set.mem_preimage, ← hπ]
  exact scheme_genericPoints_mem_dense_open X U.isOpen (U.isOpen.dense hu)
    (GenericPointAvoidance.mem_genericPoints_of_generalizingMap (Flat.generalizingMap q')
      (hη.bijOn.mapsTo hz))

lemma torsor_lift {q : Y ⟶ B} {U : B.Opens} {q' : Z ⟶ X} {t : Z ⟶ Y} {u : X ⟶ B}
    (sq : IsPullback t q' q u) {η : C ⟶ Z} [IsIso (η ∣_ q' ⁻¹ᵁ (u ⁻¹ᵁ U))]
    {π : C ⟶ X} (hπ : η ≫ q' = π) {l : C ⟶ Y} (hl : η ≫ t = l)
    (ρ : G →* Aut C) (σ : G →* Aut (Over.mk q))
    (ha : ∀ g : G, (ρ g).asIso.hom ≫ π = π)
    (he : ∀ g : G, (ρ g).asIso.hom ≫ l = l ≫ (σ g).asIso.hom.left)
    (ht : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a b : Spec (.of K) ⟶ Y),
      a ≫ q = b ≫ q → Set.range (a ≫ q) ⊆ (U : Set B) →
        ∃! g : G, b = a ≫ (σ g).asIso.hom.left)
    (K : Type u) [Field K] [IsAlgClosed K] (a b : Spec (.of K) ⟶ C)
    (hab : a ≫ π = b ≫ π) (hu : Set.range (a ≫ π) ⊆ ((u ⁻¹ᵁ U) : Set X)) :
    ∃! g : G, b = a ≫ (ρ g).asIso.hom := by
  have hw : l ≫ q = π ≫ u := by rw [← hl, ← hπ, Category.assoc, sq.w, Category.assoc]
  have hh : (a ≫ l) ≫ q = (b ≫ l) ≫ q := by
    rw [Category.assoc, hw, Category.assoc, ← Category.assoc a, hab, Category.assoc, hw]
  have hm : Set.range ((a ≫ l) ≫ q) ⊆ (U : Set B) := by
    rw [Category.assoc, hw, ← Category.assoc]
    rintro _ ⟨z, rfl⟩; exact hu ⟨z, rfl⟩
  obtain ⟨g, hg, hg'⟩ := ht K (a ≫ l) (b ≫ l) hh hm
  refine ⟨g, ?_, fun h hh' => hg' h ?_⟩
  · have hm' : Set.range (b ≫ η) ⊆ ((q' ⁻¹ᵁ (u ⁻¹ᵁ U)) : Set Z) := by
      rintro _ ⟨z, rfl⟩
      change ((b ≫ η) ≫ q') z ∈ (u ⁻¹ᵁ U)
      rw [Category.assoc, hπ, ← hab]; exact hu ⟨z, rfl⟩
    have hh' : (a ≫ (ρ g).asIso.hom) ≫ η = b ≫ η := by
      apply sq.hom_ext
      · rw [Category.assoc, hl, Category.assoc, Category.assoc b, hl, hg, he g, Category.assoc]
      · rw [Category.assoc, hπ, Category.assoc, Category.assoc, ha, hab, hπ]
    exact (lift_unique η _ _ hm').unique rfl hh'
  · dsimp only at hh' ⊢
    rw [hh', Category.assoc, he h, Category.assoc]

lemma section_square {a : A ⟶ S} {x : X ⟶ S} {r : S ⟶ A} (hr : r ≫ a = 𝟙 _)
    {u : X ⟶ pullback a x} (hf : u ≫ pullback.fst a x = x ≫ r)
    (hs : u ≫ pullback.snd a x = 𝟙 _) : IsPullback u x (pullback.fst a x) r := by
  refine .of_right ?_ hf (IsPullback.of_hasPullback a x).flip
  rw [hs, hr]
  exact .of_horiz_isIso ⟨by simp⟩

lemma cover_square {a : A ⟶ S} {x : X ⟶ S} {r : S ⟶ A} (hr : r ≫ a = 𝟙 _)
    {u : X ⟶ pullback a x} (hf : u ≫ pullback.fst a x = x ≫ r)
    (hs : u ≫ pullback.snd a x = 𝟙 _)
    {q : Y ⟶ pullback a x} {t : Z ⟶ Y} {z : Z ⟶ S}
    (sq : IsPullback t z (q ≫ pullback.fst a x) r) :
    IsPullback t (t ≫ q ≫ pullback.snd a x) q u := by
  have hw : (t ≫ q ≫ pullback.snd a x) ≫ x = z := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc q,
      ← Category.assoc, sq.w, Category.assoc, hr, Category.comp_id]
  apply IsPullback.of_bot _ _ (section_square hr hf hs)
  · rwa [hw]
  · apply pullback.hom_ext
    · rw [Category.assoc, sq.w, Category.assoc, hf, ← Category.assoc, hw]
    · rw [Category.assoc, Category.assoc _ u, hs, Category.comp_id]


/-- The two parts of the pointed test used to compare inertia subgroups. -/
def Detected (ρ : G →* Aut C) (π : C ⟶ X) (c : Spec (.of k) ⟶ C)
    (x₀ : Spec (.of k) ⟶ X) : Prop :=
  let I := componentInertia ρ (c (IsLocalRing.closedPoint k))
  (∀ (E : Scheme.{u}) (f : E ⟶ X) [IsFinite f] [Etale f]
     (e : Spec (.of k) ⟶ E), e ≫ f = x₀ → (I : Set G) ⊆ markedPullbackTest ρ π c f e) ∧
  ∃ (E : Scheme.{u}) (f : E ⟶ X) (e : Spec (.of k) ⟶ E),
    IsFinite f ∧ Etale f ∧ e ≫ f = x₀ ∧ markedPullbackTest ρ π c f e = (I : Set G)

variable [IsAlgClosed k] [Finite G]
  {x : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 x] [GeometricallyConnected x]

include x in
lemma detect (test : EtaleInertiaTestStatement.{u,v}) {q : Y ⟶ B} [IsFinite q] [Flat q]
    {U : B.Opens} [Etale (q ∣_ U)] {q' : Z ⟶ X} {t : Z ⟶ Y} {u : X ⟶ B}
    (sq : IsPullback t q' q u) {η : C ⟶ Z} [IsFinite η] (hη : IsBirational η)
    [IsIso (η ∣_ q' ⁻¹ᵁ (u ⁻¹ᵁ U))] [IsNormal C]
    {π : C ⟶ X} (hπ : η ≫ q' = π) {l : C ⟶ Y} (hl : η ≫ t = l)
    (ρ : G →* Aut C) (σ : G →* Aut (Over.mk q))
    (ha : ∀ g : G, (ρ g).asIso.hom ≫ π = π)
    (he : ∀ g : G, (ρ g).asIso.hom ≫ l = l ≫ (σ g).asIso.hom.left)
    (ht : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a b : Spec (.of K) ⟶ Y),
      a ≫ q = b ≫ q → Set.range (a ≫ q) ⊆ (U : Set B) →
        ∃! g : G, b = a ≫ (σ g).asIso.hom.left)
    {c : Spec (.of k) ⟶ C} {x₀ : Spec (.of k) ⟶ X} (hc : c ≫ π = x₀)
    (hm : Set.range (c ≫ l ≫ q) ⊆ (U : Set B)) : Detected ρ π c x₀ := by
  have : Smooth x := SmoothOfRelativeDimension.smooth 1 x
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton x
  have : IsNormal X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field x)
  have : IsIntegral X := connectedLocallyNoetherianDomainStalksIntegral X
    inferInstance inferInstance fun _ => inferInstance
  have : IsFinite q' := MorphismProperty.of_isPullback sq inferInstance
  have : Flat q' := MorphismProperty.of_isPullback sq inferInstance
  have : Etale (q' ∣_ (u ⁻¹ᵁ U)) := restrict_baseChange sq U inferInstance
  have : IsFinite π := by rw [← hπ]; infer_instance
  have : Etale (π ∣_ (u ⁻¹ᵁ U)) := by
    rw [← hπ, morphismRestrict_comp]
    exact inferInstanceAs (Etale ((η ∣_ (q' ⁻¹ᵁ (u ⁻¹ᵁ U))) ≫ (q' ∣_ (u ⁻¹ᵁ U))))
  have hw : l ≫ q = π ≫ u := by rw [← hl, ← hπ, Category.assoc, sq.w, Category.assoc]
  have hu : Set.range (c ≫ π) ⊆ ((u ⁻¹ᵁ U) : Set X) := by
    rw [hw, ← Category.assoc] at hm
    rintro _ ⟨v, rfl⟩; exact hm ⟨v, rfl⟩
  have hd := dense_cover hη hπ (u ⁻¹ᵁ U) ⟨_, hu ⟨IsLocalRing.closedPoint k, rfl⟩⟩
  have h := test k X C x π G ρ ha _ hd (torsor_lift (U := U) sq hπ hl ρ σ ha he ht) c hu
  rw [← hc]
  exact ⟨fun E f _ _ e h' => (h.1 E f e h').1, h.2⟩

variable {a : A ⟶ Spec (.of k)} [LocallyOfFiniteType a] [QuasiCompact a]
  {q : Y ⟶ pullback a x} [IsFinite q] [Flat q] [Surjective q] (D : MarkedCoverFamily q G)
  {p : N ⟶ A} (M : EquivariantNormalizationFamily D.parameterAction p)

lemma detect_fiber (test : EtaleInertiaTestStatement.{u,v}) (hx : StacksIsProjective x)
    {b : N ⟶ M.family.Z} (hb : D.IsLift M b) {s : Spec (.of k) ⟶ N} (hs : s ≫ p ≫ a = 𝟙 _) :
    Detected (geometricFiberAction M.family.proj M.action s) (cover D M s)
      (pullbackSection M.family.proj b hb.1 s) D.point := by
  let y := q ≫ pullback.fst a x
  let z := pullback.snd y p
  let t := pullback.fst z s ≫ pullback.fst y p
  let q' := t ≫ q ≫ pullback.snd a x
  let η : pullback M.family.proj s ⟶ pullback z s := normalizationBaseChange z M.family.ξ s
  let l := pullback.fst M.family.proj s ≫ M.family.toFamily
  have hr : (s ≫ p) ≫ a = 𝟙 _ := by rw [Category.assoc, hs]
  let u := pullback.lift (x ≫ s ≫ p) (𝟙 X) (by simp [hs] : (x ≫ s ≫ p) ≫ a = 𝟙 X ≫ x)
  have sq : IsPullback t q' q u := cover_square hr (pullback.lift_fst ..) (pullback.lift_snd ..)
    ((IsPullback.of_hasPullback z s).paste_horiz (.of_hasPullback y p))
  have he := norm_square z M.family.ξ s
  have hl : η ≫ t = l := by
    unfold t
    rw [← Category.assoc, show η ≫ pullback.fst z s = pullback.fst M.family.proj s ≫ M.family.ξ
      from he.w.symm, Category.assoc]
    rfl
  have hπ : η ≫ q' = cover D M s := by
    unfold q'
    rw [← Category.assoc, hl]
    unfold l cover
    rw [Category.assoc]
  have h := simultaneousNormalizationFibers _ _ _ z M.family.ξ
    (reduced_family D hx (.of_hasPullback _ _)) M.family.normalization
  have : IsFinite η := MorphismProperty.of_isPullback he h.1
  have : IsIso (η ∣_ q' ⁻¹ᵁ (u ⁻¹ᵁ D.regular)) := by
    have ho : q' ⁻¹ᵁ (u ⁻¹ᵁ D.regular) = t ⁻¹ᵁ (q ⁻¹ᵁ D.regular) :=
      congrArg (fun m => m ⁻¹ᵁ D.regular) sq.w.symm
    rw [ho]
    exact restrict_baseChange (P := MorphismProperty.isomorphisms _) he (pullback.fst y p ⁻¹ᵁ (q ⁻¹ᵁ D.regular))
      (regular_iso D M hx)
  have : Smooth M.family.proj := M.family.normalization.2.2.2.1
  have : IsNormal (pullback M.family.proj s) :=
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field (pullback.snd M.family.proj s))
  have := D.etale
  refine detect (x := x) (U := D.regular) (η := η) test sq (h.2.1 _ s).2.1 hπ hl _ D.action
    (cover_action D M s) ?_ D.torsor (cover_mark D M hb hs) ?_
  · intro g
    unfold l
    rw [← Category.assoc, geometricFiberAction_fst, Category.assoc, action_toFamily, Category.assoc]
  · unfold pullbackSection l
    rw [Category.assoc, pullback.lift_fst_assoc, Category.assoc, ← Category.assoc b, hb.2,
      Category.assoc, ← Category.assoc s]
    rintro _ ⟨v, rfl⟩
    exact D.mem ⟨_, rfl⟩




lemma pair_mono (test : EtaleInertiaTestStatement.{u,v}) (hx : StacksIsProjective x)
    (R : RadicialStratification p) {b : N ⟶ M.family.Z} (hb : D.IsLift M b)
    {s s' : Spec (.of k) ⟶ N} (hs : s ≫ p ≫ a = 𝟙 _) (hs' : s' ≫ p ≫ a = 𝟙 _)
    (hle : R.strata.label ((s ≫ p) (IsLocalRing.closedPoint k)) ≤
      R.strata.label ((s' ≫ p) (IsLocalRing.closedPoint k))) :
    fiberMonodromyPair M.family.proj M.action b hb.1 s ≤
      fiberMonodromyPair M.family.proj M.action b hb.1 s' := by
  obtain ⟨hW, htests⟩ := family_mono D M hx R hb hs hs' hle
  refine ⟨?_, hW⟩
  obtain ⟨E, f, e, hf, het, he, hI⟩ := (detect_fiber D M test hx hb hs').2
  have hi := (detect_fiber D M test hx hb hs).1 E f e he
  exact (hi.trans (htests E f e he)).trans hI.subset

end Langlands.AlgebraicGeometry.StratifiedMonodromy
