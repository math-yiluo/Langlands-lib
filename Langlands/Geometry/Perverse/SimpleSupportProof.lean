import Langlands.Geometry.Perverse.NonzeroLocus
import Langlands.Geometry.Perverse.OpenIntermediateProof

/-! # Irreducibility via extension by zero and boundary vanishing -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X U W : Scheme.{u}}

/-- Extension by zero of a restriction can only have nonzero stalks
where the original complex has nonzero stalks on the open. -/
lemma nonzeroLocus_extend_restrict (w : W ⟶ X) [IsOpenImmersion w]
    (hw : OpenExtensionStable ℓ w) (K : Db ℓ X) :
    nonzeroLocus ℓ ((extendByZero ℓ w hw).obj ((pull ℓ w).obj K)) ⊆
      nonzeroLocus ℓ K ∩ Set.range w.base := by
  let A := (pull ℓ w).obj K
  let E := (extendByZero ℓ w hw).obj A
  rintro x ⟨q, hx⟩
  by_cases h : x ∈ Set.range w.base
  · refine ⟨⟨q, ?_⟩, h⟩
    obtain ⟨y, rfl⟩ := h
    intro hy
    apply hx
    apply (isZero_stalk_pull_iff ℓ w E y q).mpr
    exact ((stalk ℓ W y q).mapIso (asIso ((extendPull ℓ w hw).unit.app A))).isZero_iff.mp
      ((isZero_stalk_pull_iff ℓ w K y q).mp hy)
  · let I := Scheme.IdealSheafData.vanishingIdeal w.opensRange.compl
    let i := I.subschemeι
    have hc : Set.range i.base = (Set.range w.base)ᶜ := by
      rw [show i = I.subschemeι from rfl, I.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have hd : Disjoint (Set.range w.base) (Set.range i.base) := hc.symm ▸ disjoint_compl_right
    have hz := isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint
      (Profinite.padicAlgClRingObj ℓ) w i hd A.obj
    obtain ⟨y, rfl⟩ := show x ∈ Set.range i.base by rw [hc]; exact h
    exfalso
    apply hx
    apply (isZero_stalk_pull_iff ℓ i E y q).mpr
    exact (ProEtale.CondensedQbarGeometricEvaluation.fiber ℓ I.subscheme y).map_isZero
      ((DerivedCategory.homologyFunctor _ q).map_isZero hz)

/-- The vanishing property for heart objects also tests sources in middle
degrees at most zero, by truncation and adjunction. -/
lemma zero_to_heart_of_boundary [TopologicalSpace.NoetherianSpace X]
    (h₀ : HasMiddleCut ℓ X 0) (j : U ⟶ X) [IsOpenImmersion j]
    (r : PushStable ℓ j) (h : PreservesHeart ℓ j) (K : Heart ℓ X)
    (hb : NoBoundary (restrictHeart ℓ j h) K) (E : Db ℓ X) (hE : le ℓ X 0 E)
    (hz : IsZero ((pull ℓ j).obj E)) (f : E ⟶ K.obj) : f = 0 := by
  let t := middleTStructure ℓ X h₀
  have : t.IsLE E 0 := ⟨hE⟩
  have : t.IsGE K.obj 0 := ⟨K.property.2⟩
  let P : Heart ℓ X := ⟨(t.truncGE 0).obj E, t.le_of_isLE _ 0, t.ge_of_isGE _ 0⟩
  have hP : IsZero ((restrictHeart ℓ j h).obj P) := by
    apply (isZero_heart_iff ℓ _).mpr
    rw [IsZero.iff_id_eq_zero]
    let T := (pull ℓ j).obj P.obj
    have : t.IsGE ((push ℓ j r).obj T) 0 := ⟨ge_push ℓ j r T 0 (h P).2⟩
    apply ((pullPush ℓ j r).homEquiv P.obj T).injective
    apply t.from_truncGE_obj_ext
    apply ((pullPush ℓ j r).homEquiv E T).symm.injective
    exact hz.eq_of_src _ _
  have hg : t.descTruncGE f 0 = 0 := congrArg (fun g : P ⟶ K ↦ g.hom)
    ((hb P hP).1 (ObjectProperty.homMk (t.descTruncGE f 0)))
  exact (t.π_descTruncGE f 0).symm.trans (by rw [hg, comp_zero])

variable {F : Type u} [Field F] (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
  (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]

include hF hne a in
set_option maxHeartbeats 1000000 in
/-- If the restriction of `K` to an open `W` is nonzero then its extension
by zero admits a nonzero map to `K`. Hence it cannot vanish on `U`. -/
lemma meets_inter_of_noBoundary (K : Heart ℓ X)
    (j : U ⟶ X) [IsOpenImmersion j] (h : PreservesHeart ℓ j)
    (hb : NoBoundary (restrictHeart ℓ j h) K)
    (w : W ⟶ X) [IsOpenImmersion w]
    (hw : (nonzeroLocus ℓ K.obj ∩ Set.range w.base).Nonempty) :
    (nonzeroLocus ℓ K.obj ∩ (Set.range w.base ∩ Set.range j.base)).Nonempty := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace W := w.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  obtain ⟨r, _⟩ := separatedDirectImage F ℓ hne X U a j
  let e := openExtensionStable ℓ w
  let A := (pull ℓ w).obj K.obj
  let E := (extendByZero ℓ w e).obj A
  have hE : le ℓ X 0 E := le_extendByZero ℓ w e a A 0 (le_pull ℓ w K.obj 0 K.property.1)
  have hn : ¬ IsZero ((pull ℓ j).obj E) := by
    intro hz
    have hv := zero_to_heart_of_boundary ℓ (hasMiddleCut F hF ℓ hne X a 0) j r h K hb E hE hz
    apply (nonzeroLocus_meets_iff ℓ w K.obj).mp hw
    rw [IsZero.iff_id_eq_zero]
    apply ((extendPull ℓ w e).homEquiv A K.obj).symm.injective
    exact (hv _).trans (hv _).symm
  obtain ⟨x, hx, hj⟩ := (nonzeroLocus_meets_iff ℓ j E).mpr hn
  obtain ⟨hk, hw'⟩ := nonzeroLocus_extend_restrict ℓ w e K.obj hx
  exact ⟨x, hk, hw', hj⟩

include hF hne a in
theorem closedSupport_of_noBoundary (K : Heart ℓ X)
    (j : U ⟶ X) [IsOpenImmersion j] (h : PreservesHeart ℓ j)
    (hb : NoBoundary (restrictHeart ℓ j h) K) :
    closedSupport ℓ K.obj = closure (nonzeroLocus ℓ K.obj ∩ Set.range j.base) := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono Set.inter_subset_left)
  intro x hx
  apply mem_closure_iff.mpr
  intro o ho hxo
  let w : X.Opens := ⟨o, ho⟩
  have hw : Set.range w.ι.base = o := w.range_ι
  obtain ⟨y, hy, hw', hj⟩ := meets_inter_of_noBoundary ℓ hF hne a K j h hb w.ι
    ⟨x, hx, hw.symm ▸ hxo⟩
  exact ⟨y, hw ▸ hw', hy, hj⟩

include hF hne a in
theorem irreducible_nonzeroLocus (K : Heart ℓ X) [Simple K] :
    IsIrreducible (nonzeroLocus ℓ K.obj) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  refine ⟨(nonzeroLocus_nonempty_iff ℓ _).mpr (fun hz ↦
    Simple.not_isZero K ((isZero_heart_iff ℓ K).mpr hz)), ?_⟩
  intro s v hs hv hks hkv
  let w : X.Opens := ⟨s, hs⟩
  let j : X.Opens := ⟨v, hv⟩
  have hw : Set.range w.ι.base = s := w.range_ι
  have hj : Set.range j.ι.base = v := j.range_ι
  have : TopologicalSpace.NoetherianSpace j.toScheme :=
    j.ι.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨h, I, hI, _⟩ := openIntermediate F hF ℓ hne X j.toScheme a j.ι
  have hn : ¬ IsZero ((restrictHeart ℓ j.ι h).obj K) := by
    rw [isZero_heart_iff]
    exact (nonzeroLocus_meets_iff ℓ j.ι K.obj).mp (hj.symm ▸ hkv)
  obtain ⟨_, _, _, _, _, _, simple_iff⟩ := hI
  have hb := ((simple_iff K).mp ⟨inferInstance, hn⟩).1
  rw [← hw, ← hj]
  exact meets_inter_of_noBoundary ℓ hF hne a K j.ι h hb w.ι (hw.symm ▸ hks)

theorem simpleSupport : SimpleSupportStatement.{u} := by
  intro F _ hF ℓ _ hne X a _ _ K
  exact ⟨fun _ j _ h hb ↦ closedSupport_of_noBoundary ℓ hF hne a K j h hb,
    fun _ ↦ (irreducible_nonzeroLocus ℓ hF hne a K).closure⟩

end Langlands.Geometry.Perverse
