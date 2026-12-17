import Langlands.Geometry.Perverse.MiddleAmplitude
import Langlands.Geometry.Perverse.MiddleTruncationProof
import WeilConjectures.CategoryTheory.Triangulated.TStructure.Homology
import WeilConjectures.CategoryTheory.Triangulated.TStructure.Karoubian
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # Detecting bounds and isomorphisms by perverse cohomology -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject

namespace Langlands.Geometry.Perverse

section Bounded

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : Triangulated.TStructure C)

private lemma zero_degree (K : C) :
    IsZero (t.homology₀.obj K) ↔ IsZero ((t.truncGELE 0 0).obj K) := by
  refine ⟨fun h ↦ t.heart.ι.map_isZero h, fun h ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  exact h.eq_of_src _ _

private lemma top_degree (K : C) [t.IsLE K 0] :
    IsZero (t.homology₀.obj K) ↔ t.IsLE K (-1) := by
  have e := (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app K))
  rw [zero_degree, t.isLE_iff_isZero_truncGE_obj (-1) 0 (by decide)]
  exact e.isZero_iff

private lemma bottom_degree (K : C) [t.IsGE K 0] :
    IsZero (t.homology₀.obj K) ↔ t.IsGE K 1 := by
  let e := (t.truncGELEIsoLEGE 0 0).app K ≪≫
    (t.truncLE 0).mapIso (asIso ((t.truncGEπ 0).app K)).symm
  rw [zero_degree, t.isGE_iff_isZero_truncLE_obj 0 1 rfl]
  exact e.isZero_iff

/-- In a bounded above object the upper bound is detected by cohomology. -/
theorem isLE_iff_vanishing (K : C) (hb : t.minus K) (n : ℤ) :
    t.IsLE K n ↔ ∀ i : ℤ, n < i → IsZero (t.homology₀.obj (K⟦i⟧)) := by
  constructor
  · intro h i hi
    have := t.isLE_of_le K n (i + -1) (by omega)
    have := t.isLE_of_le K n (i + 0) (by omega)
    have := t.isLE_shift K (i + 0) i 0
    exact (top_degree t _).mpr (t.isLE_shift K (i + -1) i (-1))
  intro h
  obtain ⟨m, hm⟩ := hb
  suffices ∀ k : ℕ, t.IsLE K (n + k) → t.IsLE K n from
    this (m - n).toNat (t.isLE_of_le K m _ (by omega))
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro he
    let i : ℤ := n + (k + 1 : ℕ)
    have := t.isLE_shift K i i 0
    have := (top_degree t _).mp (h i (by omega))
    exact ih (t.isLE_of_shift K (n + k) i (-1) (by omega))

/-- In a bounded below object the lower bound is detected by cohomology. -/
theorem isGE_iff_vanishing (K : C) (hb : t.plus K) (n : ℤ) :
    t.IsGE K n ↔ ∀ i : ℤ, i < n → IsZero (t.homology₀.obj (K⟦i⟧)) := by
  constructor
  · intro h i hi
    have := t.isGE_of_ge K (i + 1) n (by omega)
    have := t.isGE_of_ge K (i + 0) n (by omega)
    have := t.isGE_shift K (i + 0) i 0
    exact (bottom_degree t _).mpr (t.isGE_shift K (i + 1) i 1)
  intro h
  obtain ⟨m, hm⟩ := hb
  suffices ∀ k : ℕ, t.IsGE K (n - k) → t.IsGE K n from
    this (n - m).toNat (t.isGE_of_ge K _ m (by omega))
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro he
    let i : ℤ := n - (k + 1 : ℕ)
    have := t.isGE_shift K i i 0
    have := (bottom_degree t _).mp (h i (by omega))
    exact ih (t.isGE_of_shift K (n - k) i 1 (by omega))

/-- In a bounded t-structure the whole family of cohomology functors
reflects isomorphisms. -/
theorem isIso_of_cohomology (hb : ∀ K : C, t.bounded K) {A B : C} (f : A ⟶ B)
    (hf : ∀ i : ℤ, IsIso (t.homology₀.map ((shiftFunctor C i).map f))) : IsIso f := by
  let := Functor.ShiftSequence.tautological t.homology₀ ℤ
  obtain ⟨K, g, h, ht⟩ := distinguished_cocone_triangle f
  have hw := (t.homology₀.mem_homologicalKernel_trW_iff f).mpr hf
  have hz : t.homology₀.homologicalKernel K :=
    (t.homology₀.homologicalKernel.trW_iff_of_distinguished _ ht).mp hw
  have := (isLE_iff_vanishing t K (hb K).2 0).mpr fun i _ ↦ hz i
  have := (isGE_iff_vanishing t K (hb K).1 1).mpr fun i _ ↦ hz i
  apply (Triangle.isZero₃_iff_isIso₁ _ ht).mp
  rw [IsZero.iff_id_eq_zero]
  exact t.zero (𝟙 K) 0 1

end Bounded

attribute [local instance 30000] adicDerived

/-- The ordinary upper bound may increase by at most the dimension, and the
ordinary lower bound remains a middle lower bound. -/
theorem middle_bounded (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    (h : HasMiddleCut ℓ X 0) (d : ℕ) (hd : topologicalKrullDim X ≤ (d : ℕ∞)) (K : Db ℓ X) :
    (middleTStructure ℓ X h).bounded K := by
  obtain ⟨a, ha⟩ := K.property.1.1
  obtain ⟨b, hb⟩ := K.property.1.2
  refine ⟨⟨a, ⟨ge_of_ordinary ℓ K a ha⟩⟩, ⟨b + d, ⟨le_of_ordinary ℓ K _ d hd ?_⟩⟩⟩
  rwa [add_sub_cancel_right]

theorem middleAmplitude : MiddleAmplitudeStatement.{u} := by
  intro F _ hF ℓ _ hne X _ a _ _
  obtain ⟨d, hd⟩ := exists_topologicalKrullDim_le a
  let h := hasMiddleCut F hF ℓ hne X a 0
  let t := middleTStructure ℓ X h
  have hb := middle_bounded ℓ h d hd
  refine ⟨t.isIdempotentComplete_of_bounded hb, h, hb, fun K n ↦ ?_, fun A B f ↦ ?_⟩
  · exact ⟨(t.le_iff_isLE K n).trans (isLE_iff_vanishing t K (hb K).2 n),
      (t.ge_iff_isGE K n).trans (isGE_iff_vanishing t K (hb K).1 n)⟩
  · exact ⟨fun _ _ ↦ inferInstance, isIso_of_cohomology t hb f⟩

end Langlands.Geometry.Perverse
