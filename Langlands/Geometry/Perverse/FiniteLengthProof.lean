import Langlands.Geometry.Perverse.FiniteLength
import Langlands.Geometry.Perverse.GenericRankProof
import Langlands.Geometry.Perverse.LisseBoundaryProof
import Langlands.Geometry.Perverse.ClosedHeartProof
import Langlands.Geometry.Perverse.OpenIntermediateProof
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-! # Finite length by induction on closed subsets and generic rank -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section Localization

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {J : C ⥤ D} [J.IsLeftAdjoint] [J.IsRightAdjoint]
  {P : C → Prop}

private theorem image_mono_iso {X Y : C} (f : X ⟶ Y) [IsIso (J.map f)] :
    IsIso (J.map (image.ι f)) := by
  have : Epi (J.map (factorThruImage f) ≫ J.map (image.ι f)) := by
    rw [← J.map_comp, image.fac]
    infer_instance
  have := epi_of_epi (J.map (factorThruImage f)) (J.map (image.ι f))
  exact isIso_of_mono_of_epi _

private theorem image_epi_iso {X Y : C} (f : X ⟶ Y) [IsIso (J.map f)] :
    IsIso (J.map (factorThruImage f)) := by
  have : Mono (J.map (factorThruImage f) ≫ J.map (image.ι f)) := by
    rw [← J.map_comp, image.fac]
    infer_instance
  have := mono_of_mono (J.map (factorThruImage f)) (J.map (image.ι f))
  exact isIso_of_mono_of_epi _

private theorem of_simple_restriction {L R : D ⥤ C} (a : L ⊣ J) (b : J ⊣ R)
    [L.Full] [L.Faithful] [R.Full] [R.Faithful]
    (hs : ∀ K, Simple K → P K)
    (he : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (hz : ∀ A, IsZero (J.obj A) → P A) (K : C) [Simple (J.obj K)] : P K := by
  let f := a.counit.app K
  let g := b.unit.app (image f)
  have hmono := image_mono_iso (J := J) f
  have hepi := image_epi_iso (J := J) g
  have h₁ : (ShortComplex.cokernelSequence (image.ι f)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
        (inferInstanceAs (Mono (image.ι f))) inferInstance
  have h₂ : (ShortComplex.kernelSequence (factorThruImage g)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
      (inferInstanceAs (Epi (factorThruImage g)))
  refine he _ h₁ (he _ h₂ (hz _ (((h₂.map_of_exact J).isIso_g_iff).mp hepi)) ?_)
    (hz _ (((h₁.map_of_exact J).isIso_f_iff).mp hmono))
  have hb : NoBoundary J (image g) := by
    intro Z hZ
    constructor
    · intro i
      apply (cancel_mono (image.ι g)).mp
      apply (b.homEquiv Z _).symm.injective
      exact hZ.eq_of_src _ _
    · intro p
      apply (cancel_epi (factorThruImage g)).mp
      apply (cancel_epi (factorThruImage f)).mp
      apply (a.homEquiv _ Z).injective
      exact hZ.eq_of_tgt _ _
  have : Simple (J.obj (image g)) := Simple.of_iso (Y := J.obj K)
    ((asIso (J.map (factorThruImage g))).symm ≪≫ asIso (J.map (image.ι f)))
  exact hs _ hb.simple

omit [J.IsLeftAdjoint] [J.IsRightAdjoint] in
private theorem localization_step (h : HasFullAdjoints J)
    (hs : ∀ K, Simple K → P K)
    (he : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (hz : ∀ A, IsZero (J.obj A) → P A) (K : C)
    (hstep : ∀ A B : C, ∀ (f : A ⟶ K) (g : K ⟶ B) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact → ¬ IsZero (J.obj A) → ¬ IsZero (J.obj B) → P K) :
    P K := by
  obtain ⟨L, R, a, b, _, _⟩ := h
  have := a.isRightAdjoint
  have := b.isLeftAdjoint
  have := a.fullyFaithfulLOfIsIsoUnit.full
  have := a.fullyFaithfulLOfIsIsoUnit.faithful
  have := b.fullyFaithfulROfIsIsoCounit.full
  have := b.fullyFaithfulROfIsIsoCounit.faithful
  by_contra hn
  apply hn
  suffices Simple (J.obj K) from of_simple_restriction a b hs he hz K
  constructor
  intro Y i hi
  constructor
  · intro hiso hz'
    apply hn
    apply hz
    rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id i]
    exact (congrArg (fun m ↦ inv i ≫ m) hz').trans comp_zero
  · intro hne
    let f := (a.homEquiv Y K).symm i
    have hf : a.unit.app Y ≫ J.map f = i := (a.homEquiv Y K).apply_symm_apply i
    have hf' : a.unit.app Y ≫ J.map (factorThruImage f) ≫ J.map (image.ι f) = i := by
      rw [← J.map_comp, image.fac, hf]
    have hA : ¬ IsZero (J.obj (image f)) := fun h₀ ↦ hne (by
      rw [← hf', h₀.eq_of_src (J.map (image.ι f)) 0, comp_zero, comp_zero])
    have h₁ : (ShortComplex.cokernelSequence (image.ι f)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
        (inferInstanceAs (Mono (image.ι f))) inferInstance
    have hB : IsZero (J.obj (cokernel (image.ι f))) := by
      by_contra hB
      exact hn (hstep _ _ _ _ (cokernel.condition _) h₁ hA hB)
    have : IsIso (J.map (image.ι f)) := (h₁.map_of_exact J).isIso_f_iff.mpr hB
    have : Epi i := by rw [← hf']; infer_instance
    exact isIso_of_mono_of_epi _

end Localization

attribute [local instance 30000] adicDerived

section Rank

variable (ℓ : ℕ) [Fact ℓ.Prime] {X U V : Scheme.{u}}

private theorem rank_zero_shrink [IrreducibleSpace U] [IrreducibleSpace V]
    (i : U ⟶ X) [IsOpenImmersion i] (j : V ⟶ X) [IsOpenImmersion j]
    (v : V ⟶ U) [IsOpenImmersion v] (hv : v ≫ i = j)
    (hi : PreservesHeart ℓ i) (hj : PreservesHeart ℓ j) (d : ℕ) (A : Heart ℓ X)
    (hz : genericRank ℓ d ((restrictHeart ℓ i hi).obj A) = 0) :
    genericRank ℓ d ((restrictHeart ℓ j hj).obj A) = 0 := by
  rw [genericRank_zero_iff_stalk] at hz ⊢
  apply (isZero_stalk_pull_iff ℓ j A.obj _ _).mp
  rw [← hv, Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion v]
  exact (isZero_stalk_pull_iff ℓ i A.obj _ _).mpr hz

variable {F : Type u} [Field F] (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)

include hF hne in
private theorem lisse_rank_zero [IsAffine V] [IrreducibleSpace V] [AlgebraicGeometry.IsReduced V]
    (a : V ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) [SmoothOfRelativeDimension d a] (K : Heart ℓ V) (hl : LisseCohomology ℓ K.obj)
    (A : Heart ℓ V) (hn : ¬ IsZero A) (hz : genericRank ℓ d A = 0) :
    (∀ f : A ⟶ K, ¬ Mono f) ∧ (∀ g : K ⟶ A, ¬ Epi g) := by
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension a d
  obtain ⟨W, hw, hw'⟩ := ((genericRank_eq F hF ℓ hne V a d hd).1 A).2.mp hz
  obtain ⟨_, _, h, _⟩ := openHeart F hF ℓ hne V W.toScheme a W.ι
  have hb := lisseBoundary F hF ℓ hne V a d K hl W.toScheme W.ι h A
    ((isZero_heart_iff ℓ _).mpr hw')
  constructor
  · intro f hf
    apply hn
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono f).mp (by rw [Category.id_comp, zero_comp, hb.1 f])
  · intro g hg
    apply hn
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi g).mp (by rw [Category.comp_id, comp_zero, hb.2 g])

include hF hne in
set_option maxHeartbeats 1400000 in
private theorem rank_induction [AlgebraicGeometry.IsReduced X] [TopologicalSpace.NoetherianSpace X]
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (U : X.Opens) [IrreducibleSpace U.toScheme] (d : ℕ)
    [SmoothOfRelativeDimension d (U.ι ≫ a)]
    (P : Heart ℓ X → Prop) (hs : ∀ K, Simple K → P K)
    (he : ∀ S : ShortComplex (Heart ℓ X), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (hz : ∀ V : X.Opens, Nonempty V → ∀ A : Heart ℓ X, IsZero ((pull ℓ V.ι).obj A.obj) → P A)
    (K : Heart ℓ X) : P K := by
  have : QuasiCompact U.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle F hF ℓ hne X a
  let := abelianMiddle F hF ℓ hne U.toScheme (U.ι ≫ a)
  obtain ⟨_, _, h, L, R, l, r, _, _⟩ := openHeart F hF ℓ hne X U.toScheme a U.ι
  have := l.isRightAdjoint
  have := r.isLeftAdjoint
  let I := restrictHeart ℓ U.ι h
  let ρ (K : Heart ℓ X) := genericRank ℓ d (I.obj K)
  have hadd (S : ShortComplex (Heart ℓ X)) (hS : S.ShortExact) :
      ρ S.X₂ = ρ S.X₁ + ρ S.X₃ :=
    ((genericRank_eq F hF ℓ hne U.toScheme (U.ι ≫ a) d
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ a) d)).2
      (S.map I) (hS.map_of_exact I)).2
  induction K using (measure ρ).wf.induction with
  | h K ih =>
    have hu : IsIrreducible (U : Set X) := isIrreducible_iff_irreducibleSpace.mpr
      (inferInstanceAs (IrreducibleSpace U.toScheme))
    obtain ⟨V, hvu, hv, ha, hl⟩ := exists_affine_lisse ℓ K.obj U hu.nonempty
    have : QuasiCompact V.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
    have : IrreducibleSpace V.toScheme := isIrreducible_iff_irreducibleSpace.mp
      (hu.2.subset_irreducible hv V.isOpen subset_rfl hvu)
    have : IsAffine V.toScheme := ha
    have : SmoothOfRelativeDimension d (V.ι ≫ a) := by
      rw [← X.homOfLE_ι hvu, Category.assoc, ← Nat.zero_add d]
      infer_instance
    let := abelianMiddle F hF ℓ hne V.toScheme (V.ι ≫ a)
    obtain ⟨_, _, hj, ha⟩ := openHeart F hF ℓ hne X V.toScheme a V.ι
    let J := restrictHeart ℓ V.ι hj
    apply localization_step (J := J) ha hs he
      (fun A hA ↦ hz V (inferInstanceAs (Nonempty V.toScheme)) A ((isZero_heart_iff ℓ _).mp hA))
    intro A B f g w hS hA hB
    obtain ⟨_, _, l', r', _, _⟩ := ha
    have := l'.isRightAdjoint
    have := r'.isLeftAdjoint
    have : Mono f := hS.mono_f
    have : Epi g := hS.epi_g
    have hzero (T : Heart ℓ X) (hT : ¬ IsZero (J.obj T)) (h₀ : ρ T = 0) :=
      lisse_rank_zero ℓ hF hne (V.ι ≫ a) d (J.obj K) hl (J.obj T) hT
        (rank_zero_shrink ℓ U.ι V.ι (X.homOfLE hvu) (X.homOfLE_ι hvu) h hj d T h₀)
    have ha' : ρ A ≠ 0 := fun e ↦ (hzero A hA e).1 (J.map f) inferInstance
    have hb' : ρ B ≠ 0 := fun e ↦ (hzero B hB e).2 (J.map g) inferInstance
    have hρ : ρ K = ρ A + ρ B := hadd (ShortComplex.mk f g w) hS
    have ia : ρ A < ρ K := hρ.symm ▸ Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hb')
    have ib : ρ B < ρ K := hρ.symm ▸ Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero ha')
    exact he (ShortComplex.mk f g w) hS (ih A ia) (ih B ib)

end Rank

section Closed

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Z : Scheme.{u}}

/-- Closed pushforward carries short exact sequences of middle perverse
sheaves to short exact sequences. -/
theorem pushHeart_shortExact [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Z] (i : Z ⟶ X) [IsClosedImmersion i] (r : PushStable ℓ i)
    (b : ClosedBounds ℓ i r) (hX : HasMiddleCut ℓ X 0) (hZ : HasMiddleCut ℓ Z 0)
    (S : ShortComplex (Heart ℓ Z)) (hS : S.ShortExact) :
    (S.map (pushHeart ℓ i r b)).ShortExact := by
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ hZ S).mp hS
  apply (heart_shortExact_iff ℓ hX _).mpr
  let : (pull ℓ i).CommShift ℤ := by unfold pull; infer_instance
  have : (pull ℓ i).IsTriangulated := by unfold pull; infer_instance
  let := (pullPush ℓ i r).rightAdjointCommShift ℤ
  have := (pullPush ℓ i r).commShift_of_leftAdjoint ℤ
  have := (pullPush ℓ i r).isTriangulated_rightAdjoint
  exact ⟨_, (push ℓ i r).map_distinguished (Triangle.mk S.f.hom S.g.hom δ) hδ⟩

private theorem closed_step {F : Type u} [Field F] (hF : IsFiniteOrGeometric F)
    (hne : ringChar F ≠ ℓ) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (i : Z ⟶ X) [IsClosedImmersion i] (ih : LengthInduction (Heart ℓ Z))
    (P : Heart ℓ X → Prop) (hz : ∀ K, IsZero K → P K) (hs : ∀ K, Simple K → P K)
    (hi : ∀ K L, (K ≅ L) → P K → P L)
    (he : ∀ S : ShortComplex (Heart ℓ X), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (K : Heart ℓ X) (hk : closedSupport ℓ K.obj ⊆ Set.range i.base) : P K := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  obtain ⟨r, b, _, _, hc, hsimple⟩ := closedHeart F hF ℓ hne X Z a i
  let I := pushHeart ℓ i r b
  obtain ⟨L, ⟨e⟩⟩ := (hc K).mp hk
  refine hi _ _ e (ih (fun A ↦ P (I.obj A)) (fun A hA ↦ hz _ (I.map_isZero hA))
    (fun A hA ↦ hs _ ((hsimple A).mpr hA)) (fun A B f ↦ hi _ _ (I.mapIso f)) ?_ L)
  exact fun S hS ↦ he (S.map I) (pushHeart_shortExact ℓ i r b
    (hasMiddleCut F hF ℓ hne X a 0) (hasMiddleCut F hF ℓ hne Z (i ≫ a) 0) S hS)

private def closedImageSet (f : Z ⟶ X) [IsClosedImmersion f] : TopologicalSpace.Closeds X :=
  ⟨Set.range f, f.isClosedEmbedding.isClosed_range⟩

private theorem closedImageSet_lt {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (V : Y.Opens) (hv : Nonempty V) (i : Z ⟶ Y) [IsClosedImmersion i]
    (hi : Set.range i.base = (V : Set Y)ᶜ) :
    closedImageSet (i ≫ f) < closedImageSet f := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨i z, rfl⟩
  · obtain ⟨y⟩ := hv
    intro h
    obtain ⟨z, hz⟩ := h (show f y.val ∈ closedImageSet f from ⟨y.val, rfl⟩)
    have hy : y.val ∈ Set.range i.base := ⟨z, f.isClosedEmbedding.injective hz⟩
    rw [hi] at hy
    exact hy y.property

private theorem reduced_length {F : Type u} [Field F] [PerfectField F]
    (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (W : TopologicalSpace.Closeds X) :
    ∀ (Y : Scheme.{u}) [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X) [IsClosedImmersion f],
      closedImageSet f = W → LengthInduction (Heart ℓ Y) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  apply wellFounded_lt.induction W
  clear W
  intro W ih Y _ f _ hf P hz hs hi he K
  have : TopologicalSpace.NoetherianSpace Y := f.isClosedEmbedding.isInducing.noetherianSpace
  cases isEmpty_or_nonempty Y with
  | inl hy =>
    exact hz _ ((isZero_heart_iff ℓ _).mpr
      ((isZero_iff_stalks ℓ _).mpr fun y ↦ isEmptyElim y))
  | inr hy =>
    obtain ⟨U, d, _, hu, hd, _⟩ := genericLissity F ℓ Y (f ≫ a) K.obj
    have : IrreducibleSpace U.toScheme := hu
    refine rank_induction ℓ hF hne (f ≫ a) U d P hs he ?_ K
    intro V hv A ha
    let I := Scheme.IdealSheafData.vanishingIdeal V.compl
    have hI : Set.range I.subschemeι.base = (V : Set Y)ᶜ := by
      rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have hlt := (closedImageSet_lt f V hv I.subschemeι hI).trans_eq hf
    have : TopologicalSpace.NoetherianSpace V.toScheme :=
      V.ι.isOpenEmbedding.isInducing.noetherianSpace
    apply closed_step ℓ hF hne (f ≫ a) I.subschemeι (ih _ hlt _ (I.subschemeι ≫ f) rfl)
      P hz hs hi he A
    exact (closedSupport_subset_iff ℓ I.subschemeι V.ι
      (by rw [hI, compl_compl, V.range_ι]) A.obj).mpr ha

end Closed

/-- Every object of the middle heart on a finite type scheme in the given field
scope satisfies induction by simple objects and short exact sequences. -/
theorem finiteLength : FiniteLengthStatement.{u} := by
  intro F _ hF ℓ _ hne X a _ _ P hz hs hi he K
  have : PerfectField F := by
    rcases hF with hf | ⟨k, hk, hfin, ha, halg⟩
    · infer_instance
    · have : IsAlgClosed F := halg.1
      infer_instance
  let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds X)
  apply closed_step ℓ hF hne a I.subschemeι
    (reduced_length ℓ hF hne a _ _ I.subschemeι rfl) P hz hs hi he K
  rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact Set.subset_univ _

end Langlands.Geometry.Perverse
