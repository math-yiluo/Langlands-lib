import Langlands.Endoscopy.MW.KLevi
import Langlands.Endoscopy.MW.KSpaceProof
import Langlands.Endoscopy.MW.ParabolicDescentProof

/-! # Extending a twisted Levi to its real support -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
namespace KSpace
variable (K : KSpace) (i j k : K.family.Index)

private theorem frame_id {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x : T ⟶ (K.family.component i).G.X) : (K.frame.ψ i i).toFun a x = x := by
  apply ((K.frame.ψ i i).toFun a).injective
  exact (K.frame.comp i i i a x).symm

theorem adjusted_apply (g : K.GeomPoints i) {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x : T ⟶ (K.family.component j).G.X) :
    K.adjusted i j g a x = (a ≫ g) * (K.frame.ψ i j).toFun a x * (a ≫ g)⁻¹ := rfl

theorem adjusted_id {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x : T ⟶ (K.family.component i).G.X) : K.adjusted i i 1 a x = x := by
  rw [adjusted_apply, MonObj.comp_one, frame_id, one_mul, inv_one, mul_one]

theorem adjusted_comp (g : K.GeomPoints i) (h : K.GeomPoints j)
    {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (K.family.component k).G.X) :
    K.adjusted i k (g * (K.frame.ψ i j).toFun (𝟙 _) h) a x =
      K.adjusted i j g a (K.adjusted j k h a x) := by
  have e := (K.frame.ψ i j).naturality a (𝟙 _) h
  rw [Category.comp_id] at e
  rw [adjusted_apply, adjusted_apply, adjusted_apply]
  simp only [MonObj.comp_mul, ← e, map_mul, map_inv,
    ← K.frame.comp i j k, mul_inv_rev, mul_assoc]

theorem pair_refl (A : K.Pair i) : K.SamePairClass i i A A := by
  refine ⟨1, ?_⟩
  intro T a x
  rw [adjusted_id]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem pair_symm (A : K.Pair i) (B : K.Pair j) (h : K.SamePairClass i j A B) :
    K.SamePairClass j i B A := by
  obtain ⟨g, hg⟩ := h
  refine ⟨(K.frame.ψ j i).toFun (𝟙 _) g⁻¹, ?_⟩
  intro T a x
  have e := hg T a (K.adjusted j i ((K.frame.ψ j i).toFun (𝟙 _) g⁻¹) a x)
  rw [← adjusted_comp, ← K.frame.comp, frame_id, mul_inv_cancel, adjusted_id] at e
  exact ⟨e.1.symm, e.2.symm⟩

theorem pair_trans (A : K.Pair i) (B : K.Pair j) (C : K.Pair k)
    (h : K.SamePairClass i j A B) (h' : K.SamePairClass j k B C) : K.SamePairClass i k A C := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨u, hu⟩ := h'
  refine ⟨g * (K.frame.ψ i j).toFun (𝟙 _) u, ?_⟩
  intro T a x
  rw [adjusted_comp]
  exact ⟨(hg _ _ _).1.trans (hu _ _ _).1, (hg _ _ _).2.trans (hu _ _ _).2⟩

theorem adjustedSpace_pull (g : K.GeomPoints i) {T U : RealTest} (a : T ⟶ barSpec ℝ)
    (b : U ⟶ T) (x : T ⟶ (K.family.component j).G.X) :
    b ≫ K.adjustedSpace i j g a x = K.adjustedSpace i j g (b ≫ a) (b ≫ x) := by
  simp only [adjustedSpace, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc,
    K.maps.compatible.1]

theorem adjustedSpace_action (g : K.GeomPoints i) {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x y : T ⟶ (K.family.component j).G.X) :
    K.adjustedSpace i j g a x * (K.adjusted i j g a y ≫ (K.θ i).hom.hom.hom) *
      (K.adjustedSpace i j g a x)⁻¹ =
    K.adjusted i j g a (x * (y ≫ (K.θ j).hom.hom.hom) * x⁻¹) := by
  simp only [adjustedSpace, SpaceMaps.transport_apply, adjusted_apply, MonObj.mul_comp,
    GrpObj.inv_comp, map_mul, map_inv]
  have e := K.maps.intertwine i j a y
  rw [eq_mul_inv_iff_mul_eq.mpr e]
  group

private theorem adjusted_normalizer (g : K.GeomPoints i)
    (D : SubgroupFunctor (K.family.component i).G) (E : SubgroupFunctor (K.family.component j).G)
    (h : ∀ (U : RealTest) (a : U ⟶ barSpec ℝ) (y : U ⟶ (K.family.component j).G.X),
      K.adjusted i j g a y ∈ D.carrier U ↔ y ∈ E.carrier U)
    (T : RealTest) (a : T ⟶ barSpec ℝ) (x : T ⟶ (K.family.component j).G.X) :
    K.adjustedSpace i j g a x ∈ twistedNormalizer (K.θ i) D T ↔
      x ∈ twistedNormalizer (K.θ j) E T := by
  constructor
  · intro hx U b y
    have e := hx U b (K.adjusted i j g (b ≫ a) y)
    rw [adjustedSpace_pull, adjustedSpace_action, h, h] at e
    exact e
  · intro hx U b z
    obtain ⟨y, rfl⟩ := (K.adjusted i j g (b ≫ a)).surjective z
    rw [adjustedSpace_pull, adjustedSpace_action, h, h]
    exact hx U b y

theorem matches_spaces (A : K.Pair i) (B : K.Pair j) (g : K.GeomPoints i)
    (h : K.Matches i j A B g) (T : RealTest) (a : T ⟶ barSpec ℝ)
    (x : T ⟶ (K.family.component j).G.X) :
    (K.adjustedSpace i j g a x ∈ A.parabolicPoints (K.θ i) T ↔ x ∈ B.parabolicPoints (K.θ j) T) ∧
    (K.adjustedSpace i j g a x ∈ A.leviPoints (K.θ i) T ↔ x ∈ B.leviPoints (K.θ j) T) := by
  have hp := K.adjusted_normalizer i j g (SubgroupFunctor.range A.i) (SubgroupFunctor.range B.i)
    (fun U b y => (h U b y).1) T a x
  have hm := K.adjusted_normalizer i j g (SubgroupFunctor.range A.m) (SubgroupFunctor.range B.m)
    (fun U b y => (h U b y).2) T a x
  exact ⟨hp, and_congr hp hm⟩

theorem matching_origin (A : LeviSpace (K.θ i)) (B : K.Pair j)
    (h : K.SamePairClass i j A.toParabolicPair B) : Nonempty (B.Origin (K.θ j)) := by
  obtain ⟨g, hg⟩ := K.pair_symm i j _ _ h
  obtain ⟨x, hx⟩ := (parabolicDescent A.toParabolicPair (K.θ i)).1.mpr ⟨A.origin⟩
  apply (parabolicDescent B (K.θ j)).1.mp
  exact ⟨_, (K.matches_spaces j i _ _ _ hg (barSpec ℝ) (𝟙 _) x).1.mpr hx⟩

theorem extend_levi (A : LeviSpace (K.θ i)) :
    ∃ (L : KLeviSpace K) (hi : i ∈ L.support), L.part ⟨i, hi⟩ = A := by
  classical
  let S := K.pairSupport i A.toParabolicPair
  have hi : i ∈ S := ⟨_, K.pair_refl _ _⟩
  have aux : ∀ j : S, ∃ B : LeviSpace (K.θ j.val),
      K.SamePairClass i j.val A.toParabolicPair B.toParabolicPair ∧
      (j = ⟨i, hi⟩ → HEq B A) := by
    intro j
    by_cases e : j = ⟨i, hi⟩
    · subst j
      exact ⟨A, K.pair_refl _ _, fun _ => HEq.rfl⟩
    obtain ⟨B, hB⟩ := j.property
    obtain ⟨o⟩ := K.matching_origin i j.val A B hB
    exact ⟨⟨B, o⟩, hB, fun ej => (e ej).elim⟩
  choose part hpart using aux
  refine ⟨⟨S, ⟨i, hi⟩, part, ?_, ?_⟩, hi, eq_of_heq ((hpart ⟨i, hi⟩).2 rfl)⟩
  · intro j k
    exact K.pair_trans _ _ _ _ _ _ (K.pair_symm _ _ _ _ (hpart j).1) (hpart k).1
  · rintro j k ⟨B, h⟩
    exact ⟨B, K.pair_trans _ _ _ _ _ _ (hpart j).1 h⟩

end KSpace

theorem kLevi : KLeviStatement := by
  intro K
  refine ⟨K.pair_refl, K.pair_symm, K.pair_trans, K.matches_spaces, K.matching_origin,
    K.extend_levi, ?_⟩
  intro L i
  exact Set.Subset.antisymm (L.exhaustive i) fun j hj => ⟨_, L.coherent i ⟨j, hj⟩⟩

end Langlands.Endoscopy.MW
