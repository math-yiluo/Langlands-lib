import Langlands.Ngo.Nonstandard.GoodOpen

/-! # Restricting the support theorem to an open -/

noncomputable section
set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

section Lifting

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {J : C ⥤ D} {L R : D ⥤ C} {K : C} {A S : D}

/-- Lift a simple subquotient under a localization to a simple subquotient of
the original object. Only length in the source is needed. -/
theorem lift_simple_subquotient (a : L ⊣ J) (b : J ⊣ R) [IsIso a.unit] [IsIso b.counit]
    (len : LengthInduction C) (i : A ⟶ J.obj K) (p : A ⟶ S) [Mono i] [Epi p] (hs : Simple S) :
    ∃ (B T : C) (m : B ⟶ K) (q : B ⟶ T),
      Mono m ∧ Epi q ∧ Simple T ∧ Nonempty (J.obj T ≅ S) := by
  have := a.isRightAdjoint
  have := b.isLeftAdjoint
  let f := (a.homEquiv _ _).symm i
  let u := a.unit.app A ≫ J.map (factorThruImage f)
  have hu : u ≫ J.map (image.ι f) = i := by
    dsimp only [u]
    rw [Category.assoc, ← J.map_comp, image.fac]
    exact (a.homEquiv A K).apply_symm_apply i
  have : Mono u := mono_of_mono_fac hu
  have : Epi u := by unfold u; infer_instance
  have : IsIso u := isIso_of_mono_of_epi u
  let g := b.homEquiv (image f) S (inv u ≫ p)
  let v : J.obj (image g) ⟶ S := J.map (image.ι g) ≫ b.counit.app S
  have hv : J.map (factorThruImage g) ≫ v = inv u ≫ p := by
    dsimp only [v]
    rw [← Category.assoc, ← J.map_comp, image.fac]
    exact (b.homEquiv (image f) S).symm_apply_apply (inv u ≫ p)
  have : Epi v := epi_of_epi_fac hv
  have : Mono v := by unfold v; infer_instance
  have : IsIso v := isIso_of_mono_of_epi v
  have hs : Simple (J.obj (image g)) := Simple.of_iso (asIso v)
  have hn : ¬ IsZero (image g) := fun hz => Simple.not_isZero _ (J.map_isZero hz)
  obtain ⟨T, q, hq, ht⟩ := simple_quotient_of_length len (image g) hn
  have ht' : ¬ IsZero (J.obj T) := by
    intro hz
    apply Simple.not_isZero T
    apply IsZero.of_epi_eq_zero (factorThruImage f ≫ factorThruImage g ≫ q)
    apply (a.homEquiv A T).injective
    exact hz.eq_of_tgt _ _
  have : IsIso (J.map q) := isIso_of_epi_of_nonzero fun h =>
    ht' (IsZero.of_epi_eq_zero _ h)
  exact ⟨image f, T, image.ι f, factorThruImage g ≫ q, inferInstance, inferInstance,
    ht, ⟨(asIso (J.map q)).symm ≪≫ asIso v⟩⟩

end Lifting

open AlgebraicGeometry
open scoped CategoryTheory.Obj

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U : Scheme.{u}} {K L : Heart ℓ X}

/-- The support conclusion for factors meeting the good open, in the form of §7.8.3. -/
def FullSupportMeeting (j : U ⟶ X) (K : Heart ℓ X) : Prop :=
  OnSimpleSubquotients (fun T => (closedSupport ℓ T.obj ∩ Set.range j.base).Nonempty →
    closedSupport ℓ T.obj = Set.univ) K

theorem FullSupportFactors.of_iso (e : K ≅ L) (h : FullSupportFactors K) :
    FullSupportFactors L := by
  intro A S i p hi hp hs
  exact h A S (i ≫ e.inv) p inferInstance hp hs

theorem closedSupport_iso (e : K ≅ L) :
    closedSupport ℓ K.obj = closedSupport ℓ L.obj := by
  unfold closedSupport
  congr 1
  ext x
  refine exists_congr fun q => not_congr ?_
  let f := (stalk ℓ X x q).mapIso ((heart ℓ X).ι.mapIso e)
  exact ⟨fun h => h.of_iso f.symm, fun h => h.of_iso f⟩

theorem closedSupport_open (j : U ⟶ X) [IsOpenImmersion j] (h : PreservesHeart ℓ j)
    (K : Heart ℓ X) : closedSupport ℓ ((restrictHeart ℓ j h).obj K).obj =
      j.base ⁻¹' closedSupport ℓ K.obj := by
  change closure (nonzeroLocus ℓ ((pull ℓ j).obj K.obj)) = _
  rw [nonzeroLocus_pull]
  exact (j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous _).symm

theorem meets_support_iff [TopologicalSpace.NoetherianSpace U] (j : U ⟶ X)
    [IsOpenImmersion j] (h : PreservesHeart ℓ j) (K : Heart ℓ X) :
    (closedSupport ℓ K.obj ∩ Set.range j.base).Nonempty ↔
      ¬ IsZero ((restrictHeart ℓ j h).obj K) := by
  rw [closedSupport, closure_inter_open_nonempty_iff j.isOpenEmbedding.isOpen_range,
    nonzeroLocus_meets_iff, isZero_heart_iff]
  rfl

section Restriction

variable (F : Type u) [Field F] (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (j : U ⟶ X) [IsOpenImmersion j] (h : PreservesHeart ℓ j)

include hF hne a

set_option maxHeartbeats 1200000 in
theorem FullSupportMeeting.restrict (len : LengthInduction (Heart ℓ X))
    (hK : FullSupportMeeting j K) : FullSupportFactors ((restrictHeart ℓ j h).obj K) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle F hF ℓ hne X a
  let := abelianMiddle F hF ℓ hne U (j ≫ a)
  obtain ⟨_, _, _, _, _, l, r, _, _, hl, hr, _⟩ := openIntermediate F hF ℓ hne X U a j
  intro A S i p hi hp hs
  obtain ⟨B, T, m, q, hm, hq, ht, ⟨e⟩⟩ := lift_simple_subquotient l r len i p hs
  have hn : ¬ IsZero ((restrictHeart ℓ j h).obj T) :=
    fun hz => Simple.not_isZero S (hz.of_iso e.symm)
  have ht' := hK B T m q hm hq ht ((meets_support_iff j h T).mpr hn)
  rw [← closedSupport_iso e, closedSupport_open j h T, ht', Set.preimage_univ]

set_option maxHeartbeats 1200000 in
theorem fullSupportMeeting_iff (hd : DenseRange j.base) (len : LengthInduction (Heart ℓ X)) :
    FullSupportMeeting j K ↔ FullSupportFactors ((restrictHeart ℓ j h).obj K) := by
  refine ⟨FullSupportMeeting.restrict F hF hne a j h len, ?_⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle F hF ℓ hne X a
  let := abelianMiddle F hF ℓ hne U (j ≫ a)
  obtain ⟨_, _, hI, _, _, l, r, _⟩ := openIntermediate F hF ℓ hne X U a j
  have := l.isRightAdjoint
  have := r.isLeftAdjoint
  intro hK A T i p hi hp ht hm
  have hs := ((hI.2.2.2.2.2.2 T).mp ⟨ht, (meets_support_iff j h T).mp hm⟩).2
  let J := restrictHeart ℓ j h
  have he := hK (J.obj A) (J.obj T) (J.map i) (J.map p) inferInstance inferInstance hs
  change closedSupport ℓ ((restrictHeart ℓ j h).obj T).obj = Set.univ at he
  rw [closedSupport_open j h T] at he
  have hr : Set.range j.base ⊆ closedSupport ℓ T.obj := by
    rintro _ ⟨y, rfl⟩
    exact show y ∈ j.base ⁻¹' closedSupport ℓ T.obj from he.symm ▸ Set.mem_univ y
  exact Set.eq_univ_of_forall fun x => closure_minimal hr isClosed_closure (hd x)

include j in
set_option maxHeartbeats 1200000 in
theorem lengthInduction_restrict (len : LengthInduction (Heart ℓ X)) :
    LengthInduction (Heart ℓ U) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  obtain ⟨hj, I, hI, _, _, l, r, _⟩ := openIntermediate F hF ℓ hne X U a j
  let J := restrictHeart ℓ j hj
  obtain ⟨e⟩ := hI.1
  intro P hz hs he ht K
  apply he (J.obj (I.obj K)) K (e.app K)
  apply len (fun A => P (J.obj A))
  · intro A hA
    apply hz
    rw [isZero_heart_iff]
    exact (pull ℓ j).map_isZero ((isZero_heart_iff ℓ A).mp hA)
  · intro A hA
    by_cases hzero : IsZero (J.obj A)
    · exact hz _ hzero
    exact hs _ (((hI.2.2.2.2.2.2 A).mp ⟨hA, hzero⟩).2)
  · intro A B f
    exact he _ _ (J.mapIso f)
  · intro S hS
    exact ht _ (shortExact_restrictHeart j hj (hasMiddleCut F hF ℓ hne X a 0)
      (hasMiddleCut F hF ℓ hne U (j ≫ a) 0) S hS)

end Restriction

/-- A family of spaces over `X`, each presented as an open of an ambient scheme.
Each member has a nonempty open mapping into `U`. -/
structure SupportCover (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] (j : U ⟶ X) where
  ι : Type v
  Z : ι → Scheme.{u}
  Y : ι → Scheme.{u}
  V : ι → Scheme.{u}
  b : ∀ i, Z i ⟶ Spec (.of E)
  [lft : ∀ i, LocallyOfFiniteType (b i)]
  [qc : ∀ i, QuasiCompact (b i)]
  g : ∀ i, Y i ⟶ Z i
  [goodOpen : ∀ i, IsOpenImmersion (g i)]
  p : ∀ i, Y i ⟶ X
  hp : ∀ i, PreservesHeart ℓ (p i)
  r : ∀ i, V i ⟶ Y i
  [testOpen : ∀ i, IsOpenImmersion (r i)]
  [testNonempty : ∀ i, Nonempty (V i)]
  cover : ∀ x : X, ∃ i, x ∈ Set.range (p i).base
  maps : ∀ i (v : V i), p i (r i v) ∈ Set.range j.base

namespace SupportCover

attribute [local instance] lft qc goodOpen testOpen testNonempty

variable {E : Type u} [Field E] {j : U ⟶ X} (D : SupportCover.{u,v} ℓ E j)

/-- The pullback on each member is the restriction of an ambient object
whose simple factors meeting that member have full support. -/
def HasSupportedLift (K : Heart ℓ X) : Prop :=
  ∀ i, ∃ (h : PreservesHeart ℓ (D.g i)) (T : Heart ℓ (D.Z i)),
    FullSupportMeeting (D.g i) T ∧
    Nonempty ((restrictHeart ℓ (D.g i) h).obj T ≅ (restrictHeart ℓ (D.p i) (D.hp i)).obj K)

theorem fullSupport (hE : IsFiniteOrGeometric E) (hne : ringChar E ≠ ℓ)
    (len : ∀ i, LengthInduction (Heart ℓ (D.Z i))) (hK : D.HasSupportedLift K) (i : D.ι) :
    FullSupportFactors ((restrictHeart ℓ (D.p i) (D.hp i)).obj K) := by
  obtain ⟨h, T, ht, ⟨e⟩⟩ := hK i
  exact (ht.restrict E hE hne (D.b i) (D.g i) h (len i)).of_iso e

variable [IsOpenImmersion j] (h : PreservesHeart ℓ j)
    (F : Type u) [Field F] (hF : IsFiniteOrGeometric F) (hE : IsFiniteOrGeometric E)
    (hne : ringChar F ≠ ℓ) (hne' : ringChar E ≠ ℓ)
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (len : ∀ i, LengthInduction (Heart ℓ (D.Z i)))

include hF hE hne hne' a len

set_option maxHeartbeats 1500000 in
theorem noBoundarySubquotients (hK : D.HasSupportedLift K) :
    NoBoundarySubquotients (restrictHeart ℓ j h) K := by
  have : ∀ i, QuasiCompact (D.g i) := by
    intro i
    have : IsLocallyNoetherian (D.Z i) := LocallyOfFiniteType.isLocallyNoetherian (D.b i)
    have : CompactSpace (D.Z i) := QuasiCompact.compactSpace_of_compactSpace (D.b i)
    have : IsNoetherian (D.Z i) := ⟨⟩
    have : TopologicalSpace.NoetherianSpace (D.Y i) :=
      (D.g i).isOpenEmbedding.isInducing.noetherianSpace
    exact ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  exact noBoundarySubquotients_of_full_support_cover j h D.p D.hp D.r D.cover D.maps
    F E hF hE hne hne' a
    (fun i => D.g i ≫ D.b i)
    (fun i => lengthInduction_restrict E hE hne' (D.b i) (D.g i) (len i))
    (D.fullSupport hE hne' len hK)

theorem iso_of_supported_lifts (hK : D.HasSupportedLift K) (hL : D.HasSupportedLift L)
    (e : (restrictHeart ℓ j h).obj K ≅ (restrictHeart ℓ j h).obj L) :
    Nonempty (K ≅ L) :=
  iso_on_good_open F hF hne a j h
    (D.noBoundarySubquotients h F hF hE hne hne' a len hK)
    (D.noBoundarySubquotients h F hF hE hne hne' a len hL) e

end SupportCover

end Langlands.Ngo.Nonstandard
