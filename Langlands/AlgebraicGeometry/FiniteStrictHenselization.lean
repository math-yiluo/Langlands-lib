import Langlands.AlgebraicGeometry.PointedStrictHenselization
import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationFiniteBaseChange
import WeilConjectures.AlgebraicGeometry.Morphisms.Finite.GeometricFiber

/-! # Finite morphisms over a strict henselization -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

open Scheme

variable {X Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- The pullback of a scheme to the small strict henselization. -/
noncomputable abbrev strictHenselizationPullback (π : Z ⟶ X) (x : Spec (.of Ω) ⟶ X) :=
  pullback π (strictHenselizationStructuralMap x)

/-- The points of the pullback over the closed point of the strict henselization. -/
def StrictHenselizationClosedFiber (π : Z ⟶ X) (x : Spec (.of Ω) ⟶ X) : Type u :=
  {p : strictHenselizationPullback π x //
    pullback.snd π (strictHenselizationStructuralMap x) p = strictHenselizationPoint x default}

variable (π : Z ⟶ X) [IsFinite π] (x : Spec (.of Ω) ⟶ X)

private theorem exists_closedFiberLift (i : StrictHenselizationClosedFiber π x) :
    ∃ z : (pullback.snd π (strictHenselizationStructuralMap x)).GeometricFiber
      (strictHenselizationPoint x), z.1 default = i.1 :=
  Hom.GeometricFiber.exists_apply_default_eq _ _ i.1 i.2

instance : Finite (StrictHenselizationClosedFiber π x) :=
  Finite.of_surjective
    (fun z : (pullback.snd π (strictHenselizationStructuralMap x)).GeometricFiber
        (strictHenselizationPoint x) ↦
      (⟨z.1 default, by
        change (z.1 ≫ pullback.snd π (strictHenselizationStructuralMap x)) default = _
        rw [z.2]⟩ : StrictHenselizationClosedFiber π x))
    (fun i ↦ let ⟨z, hz⟩ := exists_closedFiberLift π x i; ⟨z, Subtype.ext hz⟩)

private noncomputable def closedFiberLift (i : StrictHenselizationClosedFiber π x) :
    (pullback.snd π (strictHenselizationStructuralMap x)).GeometricFiber
      (strictHenselizationPoint x) :=
  Classical.choose (exists_closedFiberLift π x i)

/-- A geometric lift to `Z` through the specified point of the closed fibre. -/
noncomputable def strictHenselizationClosedFiberPoint (i : StrictHenselizationClosedFiber π x) :
    Spec (.of Ω) ⟶ Z :=
  (closedFiberLift π x i).1 ≫ pullback.fst π (strictHenselizationStructuralMap x)

@[reassoc (attr := simp)]
theorem strictHenselizationClosedFiberPoint_comp (i : StrictHenselizationClosedFiber π x) :
    strictHenselizationClosedFiberPoint π x i ≫ π = x := by
  rw [strictHenselizationClosedFiberPoint, Category.assoc, pullback.condition,
    ← Category.assoc, (closedFiberLift π x i).2, strictHenselizationPoint_toBase]

variable {π x} in
/-- Map a strict henselization at a chosen geometric lift into the finite pullback. -/
noncomputable def strictHenselizationToFinitePullback {z : Spec (.of Ω) ⟶ Z} (h : z ≫ π = x) :
    strictHenselizationScheme z ⟶ strictHenselizationPullback π x :=
  pullback.lift (strictHenselizationStructuralMap z) (strictHenselizationMapOfCompEq π h)
    (strictHenselizationMapOfCompEq_toBase π h).symm

omit [IsFinite π] in
@[reassoc (attr := simp)]
theorem strictHenselizationToFinitePullback_fst {z : Spec (.of Ω) ⟶ Z} (h : z ≫ π = x) :
    strictHenselizationToFinitePullback h ≫ pullback.fst π (strictHenselizationStructuralMap x) =
      strictHenselizationStructuralMap z :=
  pullback.lift_fst _ _ _

omit [IsFinite π] in
@[reassoc (attr := simp)]
theorem strictHenselizationToFinitePullback_snd {z : Spec (.of Ω) ⟶ Z} (h : z ≫ π = x) :
    strictHenselizationToFinitePullback h ≫ pullback.snd π (strictHenselizationStructuralMap x) =
      strictHenselizationMapOfCompEq π h :=
  pullback.lift_snd _ _ _

private theorem finitePullback_clopen {z : Spec (.of Ω) ⟶ Z} (h : z ≫ π = x) :
    IsOpenImmersion (strictHenselizationToFinitePullback h) ∧
      IsClosedImmersion (strictHenselizationToFinitePullback h) := by
  subst x
  let e := strictHenselizationComparison (z ≫ π)
  let a := strictLocalizationToBase (z ≫ π)
  let b := strictHenselizationStructuralMap (z ≫ π)
  have he : e.inv ≫ b = a := by
    change e.inv ≫ strictHenselizationStructuralMap (z ≫ π) = _
    rw [← strictHenselizationComparison_hom_toBase (z ≫ π), Iso.inv_hom_id_assoc]
  have hp : IsPullback (pullback.snd a π) (pullback.fst a π ≫ e.inv) π b :=
    (IsPullback.of_hasPullback a π).flip.of_iso (.refl _) (.refl _) e.symm (.refl _)
      (by simp) (by simp) (by simp) (by simpa using he.symm)
  have hm : strictHenselizationToFinitePullback (π := π) (z := z) rfl =
      (strictHenselizationComparison z).hom ≫ strictLocalizationToPullback π z ≫
        hp.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [strictHenselizationToFinitePullback_fst, Category.assoc, Category.assoc,
        hp.isoPullback_hom_fst, strictLocalizationToPullback_snd,
        strictHenselizationComparison_hom_toBase]
    · rw [strictHenselizationToFinitePullback_snd, Category.assoc, Category.assoc,
        hp.isoPullback_hom_snd, strictLocalizationToPullback_fst_assoc]
      apply (cancel_mono e.hom).1
      rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
      exact strictHenselizationMapOfCompEq_comparison π z
  rw [hm]
  exact ⟨inferInstance, inferInstance⟩

instance strictHenselizationToFinitePullback_isOpenImmersion {z : Spec (.of Ω) ⟶ Z}
    (h : z ≫ π = x) : IsOpenImmersion (strictHenselizationToFinitePullback h) :=
  (finitePullback_clopen π x h).1

instance strictHenselizationToFinitePullback_isClosedImmersion {z : Spec (.of Ω) ⟶ Z}
    (h : z ≫ π = x) : IsClosedImmersion (strictHenselizationToFinitePullback h) :=
  (finitePullback_clopen π x h).2

/-- The component of the finite pullback through the specified point of the closed fibre. -/
noncomputable abbrev strictHenselizationClosedFiberInclusion
    (i : StrictHenselizationClosedFiber π x) :=
  strictHenselizationToFinitePullback (strictHenselizationClosedFiberPoint_comp π x i)

@[simp]
theorem strictHenselizationClosedFiberInclusion_closedPoint (i : StrictHenselizationClosedFiber π x) :
    strictHenselizationClosedFiberInclusion π x i
      (strictHenselizationPoint (strictHenselizationClosedFiberPoint π x i) default) = i.1 := by
  have h : strictHenselizationPoint (strictHenselizationClosedFiberPoint π x i) ≫
      strictHenselizationClosedFiberInclusion π x i = (closedFiberLift π x i).1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, strictHenselizationToFinitePullback_fst,
        strictHenselizationPoint_toBase]
      rfl
    · rw [Category.assoc, strictHenselizationToFinitePullback_snd,
        strictHenselizationPoint_mapOfCompEq]
      exact (closedFiberLift π x i).2.symm
  change (strictHenselizationPoint (strictHenselizationClosedFiberPoint π x i) ≫
    strictHenselizationClosedFiberInclusion π x i) default = _
  rw [h]
  exact Classical.choose_spec (exists_closedFiberLift π x i)

private theorem specializes_strictHenselizationPoint {Y : Scheme.{u}}
    (y : Spec (.of Ω) ⟶ Y) (p : strictHenselizationScheme y) :
    p ⤳ strictHenselizationPoint y default := by
  let e := strictHenselizationComparison y
  have := isStrictlyHenselianLocalRing_strictHenselization y
  apply e.hom.isOpenEmbedding.isInducing.specializes_iff.1
  have he : e.hom (strictHenselizationPoint y default) =
      IsLocalRing.closedPoint (strictHenselization y) := by
    change (strictHenselizationPoint y ≫ e.hom) default = _
    rw [strictHenselizationPoint_comparison]
    exact spec_map_strictHenselizationEval_apply y _
  rw [he]
  exact IsLocalRing.specializes_closedPoint _

private theorem finitePullback_cover (p : strictHenselizationPullback π x) :
    ∃ i : StrictHenselizationClosedFiber π x,
      p ∈ (strictHenselizationClosedFiberInclusion π x i).opensRange := by
  let q := pullback.snd π (strictHenselizationStructuralMap x)
  have hs := specializes_strictHenselizationPoint x (q p)
  obtain ⟨p', hpp', hp'⟩ := q.isClosedMap.specializingMap hs
  let i : StrictHenselizationClosedFiber π x := ⟨p', hp'⟩
  refine ⟨i, hpp'.mem_open (strictHenselizationClosedFiberInclusion π x i).opensRange.2 ?_⟩
  exact ⟨_, strictHenselizationClosedFiberInclusion_closedPoint π x i⟩

private theorem finitePullback_disjoint :
    Pairwise (fun i j : StrictHenselizationClosedFiber π x ↦ Disjoint
      (Set.range (strictHenselizationClosedFiberInclusion π x i))
      (Set.range (strictHenselizationClosedFiberInclusion π x j))) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro p hpi hpj
  have spec (a : StrictHenselizationClosedFiber π x) (q : strictHenselizationPullback π x)
      (hq : q ∈ Set.range (strictHenselizationClosedFiberInclusion π x a)) : q ⤳ a.1 := by
    obtain ⟨s, rfl⟩ := hq
    have hs := (specializes_strictHenselizationPoint _ s).map
      (strictHenselizationClosedFiberInclusion π x a).continuous
    simpa only [strictHenselizationClosedFiberInclusion_closedPoint] using hs
  have hi := (spec j p hpj).mem_closed
    (strictHenselizationClosedFiberInclusion π x i).isClosedEmbedding.isClosed_range hpi
  have hj := (spec i p hpi).mem_closed
    (strictHenselizationClosedFiberInclusion π x j).isClosedEmbedding.isClosed_range hpj
  exact hij (Subtype.ext ((spec j i.1 hj).antisymm (spec i j.1 hi)).eq)

/-- The strict henselizations at the chosen lifts form a coproduct even after base change. -/
theorem strictHenselizationClosedFiber_cofan_of_isPullback {T : Scheme.{u}}
    (c : T ⟶ strictHenselizationPullback π x) {P : StrictHenselizationClosedFiber π x → Scheme.{u}}
    (f : ∀ i, P i ⟶ T)
    (g : ∀ i, P i ⟶ strictHenselizationScheme (strictHenselizationClosedFiberPoint π x i))
    (h : ∀ i, IsPullback (f i) (g i) c (strictHenselizationClosedFiberInclusion π x i)) :
    Nonempty (IsColimit (Cofan.mk T f)) := by
  have (i : StrictHenselizationClosedFiber π x) : IsOpenImmersion (f i) :=
    MorphismProperty.of_isPullback (h i).flip inferInstance
  have hr (i : StrictHenselizationClosedFiber π x) : Set.range (f i) =
      c ⁻¹' Set.range (strictHenselizationClosedFiberInclusion π x i) := by
    rw [← Scheme.Pullback.range_fst, ← (h i).isoPullback_hom_fst]
    exact (h i).isoPullback.hom.homeomorph.surjective.range_comp _
  apply nonempty_isColimit_cofanMk_of
  · apply top_unique
    intro p _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    obtain ⟨i, hi⟩ := finitePullback_cover π x (c p)
    refine ⟨i, ?_⟩
    change p ∈ Set.range (f i)
    rw [hr]
    exact hi
  · intro i j hij
    apply TopologicalSpace.Opens.coe_disjoint.mp
    change Disjoint (Set.range (f i)) (Set.range (f j))
    rw [hr, hr]
    exact (finitePullback_disjoint π x hij).preimage c

/-- The finite pullback is the coproduct of the strict henselizations at the chosen lifts. -/
theorem strictHenselizationClosedFiber_cofan :
    Nonempty (IsColimit (Cofan.mk _ (strictHenselizationClosedFiberInclusion π x))) :=
  strictHenselizationClosedFiber_cofan_of_isPullback π x (𝟙 _) _ (fun _ ↦ 𝟙 _)
    (fun _ ↦ IsPullback.of_id_snd)

end Langlands.AlgebraicGeometry
