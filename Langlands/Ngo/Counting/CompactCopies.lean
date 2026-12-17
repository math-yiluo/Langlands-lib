import Langlands.Ngo.Counting.GeometricCompactProof
import Langlands.Ngo.Counting.CompactModelCount
import WeilConjectures.TraceFormula.LocalTerm

/-! # Trace on an equivariant disjoint union -/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Counting

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] {X Y : Over (Spec (.of K))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {ι : Type*} [Fintype ι] (j : ι → (X ⟶ Y)) [∀ t, IsOpenImmersion (j t).left]
  [∀ t, IsClosedImmersion (j t).left]
  (hd : Pairwise fun t t' ↦ Disjoint (Set.range (j t).left.base) (Set.range (j t').left.base))
  (hc : ⋃ t, Set.range (j t).left.base = Set.univ)

private lemma remove_iso {C : Type*} [Category C] {A B D : C} (f : A ⟶ B)
    (e : B ⟶ D) [IsIso e] (g : D ⟶ A) (h : g ≫ f ≫ e = 𝟙 _) :
    ∃ s : B ⟶ A, s ≫ f = 𝟙 _ ∧ f ≫ s = (f ≫ e) ≫ g := by
  refine ⟨e ≫ g, ?_, (Category.assoc ..).symm⟩
  rw [← cancel_mono e, Category.assoc, Category.assoc, h, Category.comp_id, Category.id_comp]

private lemma unit_section (r : X ⟶ Y) [IsOpenImmersion r.left] [IsClosedImmersion r.left]
    (A : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    let f := (boundedConstructibleUpperStarLowerStarAdjunction ℓ r).unit.app A
    ∃ s, s ≫ f = 𝟙 _ ∧ f ≫ s = (clopenIdempotent ℓ r).app A := by
  dsimp only
  rw [clopenIdempotent_app, Adjunction.clopenSection, ← conjugateIsoEquiv_apply_hom]
  apply remove_iso
  exact Adjunction.clopenCounit_comp_clopenSection _ _ _ _ _
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_clopen ℓ r) A

private lemma transfer_sections {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] {A : C} {B : ι → C} {V : D}
    (f : ∀ t, A ⟶ B t) (g : ∀ t, B t ⟶ A) (h : ∀ t, g t ≫ f t = 𝟙 _)
    (hs : ∑ t, f t ≫ g t = 𝟙 A) (F : C ⥤ D) [F.Additive]
    (e : ∀ t, F.obj (B t) ⟶ V) [∀ t, IsIso (e t)] :
    ∃ s : ι → (V ⟶ F.obj A), (∀ t, s t ≫ (F.map (f t) ≫ e t) = 𝟙 V) ∧
      ∑ t, (F.map (f t) ≫ e t) ≫ s t = 𝟙 _ := by
  refine ⟨fun t ↦ inv (e t) ≫ F.map (g t), fun t ↦ ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (F.map _), ← F.map_comp, h]
    simp
  · simpa only [Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_sum,
      Functor.map_comp, CategoryTheory.Functor.map_id] using congrArg F.map hs

include hd hc in
private lemma compact_sections :
    ∃ s : ι → (compactUnit ℓ X ⟶ compactUnit ℓ Y),
      (∀ t, s t ≫ compactUnitMap ℓ (j t) = 𝟙 _) ∧
      ∑ t, compactUnitMap ℓ (j t) ≫ s t = 𝟙 _ := by
  choose g h h' using fun t ↦ unit_section ℓ (j t) (𝟙_ _)
  have hs := sum_clopenIdempotent_app (ℓ := ℓ) (fun _ ↦ X) j hd hc (𝟙_ _)
  simp_rw [← h'] at hs
  let e := fun t ↦
    (boundedConstructibleLowerShriek ℓ (toPoint Y)).map
      ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (j t)).inv.app
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (j t)).obj (𝟙_ _))) ≫
    (boundedConstructibleLowerShriekCompToPoint ℓ (j t)).hom.app _ ≫
    (boundedConstructibleLowerShriek ℓ (toPoint X)).map
      (Functor.Monoidal.εIso (boundedConstructibleUpperStar
        (Profinite.padicAlgClRingObj ℓ) ℓ (j t))).inv
  have (t : ι) : IsIso (e t) := by unfold e; infer_instance
  simpa only [compactUnitMap, compactUnit, compactPullback_app, Category.assoc, e, Functor.id_obj] using!
    transfer_sections _ g h hs (boundedConstructibleLowerShriek ℓ (toPoint Y)) e

private lemma trace_copies {L : Type*} [Field L]
    {V W : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]
    (r : ι → (V →ₗ[L] W)) (s : ι → (W →ₗ[L] V))
    (h : ∀ t, (r t).comp (s t) = LinearMap.id) (hs : ∑ t, (s t).comp (r t) = LinearMap.id)
    (a : V →ₗ[L] V) (b : W →ₗ[L] W) (hab : ∀ t, (r t).comp a = b.comp (r t)) :
    LinearMap.trace L V a = (Fintype.card ι : L) * LinearMap.trace L W b := by
  have ha : a = ∑ t, (s t).comp ((r t).comp a) := by
    ext v
    simpa [LinearMap.sum_apply] using (LinearMap.congr_fun hs (a v)).symm
  rw [ha, map_sum]
  have ht (t : ι) : LinearMap.trace L V ((s t).comp ((r t).comp a)) =
      LinearMap.trace L W b := by
    rw [LinearMap.trace_comp_comm', hab, LinearMap.comp_assoc, h t, LinearMap.comp_id]
  simp [ht, nsmul_eq_mul]

include hd hc in
private lemma trace_compactMap_copies [IsSepClosed K] (i : ℤ)
    (f : X ⟶ X) [IsProper f.left] (g : Y ⟶ Y) [IsProper g.left]
    (he : ∀ t, j t ≫ g = f ≫ j t) :
    LinearMap.trace (PadicAlgCl ℓ) _ (compactMap ℓ i g) =
      (Fintype.card ι : PadicAlgCl ℓ) * LinearMap.trace (PadicAlgCl ℓ) _ (compactMap ℓ i f) := by
  have := (geometricCompact ℓ K X).1 i
  have := (geometricCompact ℓ K Y).1 i
  obtain ⟨s,h,hs⟩ := compact_sections ℓ j hd hc
  let D := (boundedConstructible
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (point K).left)).ι ⋙ gradedHom ℓ K (-i)
  refine trace_copies (fun t ↦ compactMap ℓ i (j t)) (fun t ↦ (D.map (s t)).hom) ?_ ?_ _ _ ?_
  · intro t
    have h' := congrArg D.map (h t)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h'
    exact congrArg ModuleCat.Hom.hom h'
  · have h' := congrArg D.map hs
    rw [Functor.map_sum, CategoryTheory.Functor.map_id] at h'
    simp only [Functor.map_comp] at h'
    have hh := congrArg ModuleCat.Hom.hom h'
    rw [ModuleCat.hom_sum] at hh
    exact hh
  · intro t
    rw [← (geometricCompact ℓ K Y).2.2.2 Y g |>.2 X (j t) i,
        ← (geometricCompact ℓ K Y).2.2.2 X (j t) |>.2 X f i]
    congr 1
    exact he t

include hd hc in
/-- A proper endomorphism acting as `f` on each clopen copy has compact trace
multiplied by the number of copies. -/
lemma compactTrace_copies [IsSepClosed K] (f : X ⟶ X) [IsProper f.left]
    (g : Y ⟶ Y) [IsProper g.left] (he : ∀ t, j t ≫ g = f ≫ j t) :
    compactTrace ℓ g = (Fintype.card ι : PadicAlgCl ℓ) * compactTrace ℓ f := by
  unfold compactTrace
  rw [← smul_eq_mul, smul_finsum]
  apply finsum_congr
  intro i
  rw [trace_compactMap_copies ℓ j hd hc i f g he, smul_eq_mul, mul_smul_comm]

end Langlands.Ngo.Counting
