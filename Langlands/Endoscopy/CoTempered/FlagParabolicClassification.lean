import Langlands.Endoscopy.CoTempered.StandardFlagModels
import Langlands.GroupScheme.Rational.PointContainmentFromDensity

/-! # Classification of rational parabolic point images by flag stabilizers -/

noncomputable section
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Aubert.General Aubert.General.RationalPointFamily
open Aubert.General.RepresentedParabolic
universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    (D : RationalRealization F G)
local notation "test" => Over.mk (𝟙 (Spec (CommRingCat.of F)))

theorem equiv_mem_standardAt (I : Finset D.chart.Roots) (x y : D.chart.X) :
    D.equiv y ∈ D.standardAt I x ↔ x⁻¹ * y * x ∈ parabolic D.chart.i D.chart.ν I := by
  change x⁻¹ * D.equiv.symm (D.equiv y) * x ∈ parabolic D.chart.i D.chart.ν I ↔ _
  rw [ContinuousMulEquiv.symm_apply_apply]

/-- Point containment in a rational parabolic detects containment of the standard
parabolic functor, by density over the local field. -/
theorem exists_standard_of_le (I : Finset D.chart.Roots) {P : Subgroup G}
    (hP : P ∈ D.parabolics) (hle : D.standardAt I 1 ≤ P) :
    ∃ J : Finset D.chart.Roots, I ⊆ J ∧ P = D.standardAt J 1 := by
  obtain ⟨Q, p, hp, hP⟩ := hP
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F D.chart.G D.chart.reductive Q p
    hp.isClosedSubgroup).mp hp
  have hinc : standardParabolic D.chart.i D.chart.ν (rootSet D.chart.i D.chart.ν I) ≤
      Dynamic.parabolic χ := by
    obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F D.chart.G D.chart.reductive
      D.chart.T D.chart.i D.chart.maximal D.chart.ν D.chart.generic _
      (rootSet_subset D.chart.i D.chart.ν I)
    obtain ⟨A, _, _, a, _, _, ha, _, _, _, he, _, _⟩ :=
      exists_dynamicParabolicDatum D.chart.reductive (CommGroupScheme.groupHom ζ ≫ D.chart.i)
    rw [← (hcompare ζ hζ).1] at he
    have := ha.isClosedSubgroup.isAffineHom
    have := ha.smooth
    have := D.chart.reductive.smooth
    have := D.chart.reductive.connectedSpace
    have := ha.connectedSpace
    rw [← he, ← hχ]
    apply SubgroupFunctor.range_le_of_localField_points hp.isClosedSubgroup
    rw [he]
    intro y hy
    apply (hP y).mpr
    apply hle
    rw [equiv_mem_standardAt, inv_one, one_mul, mul_one]
    exact hy
  have hmin : Dynamic.parabolic (CommGroupScheme.groupHom D.chart.ν ≫ D.chart.i) ≤
      Dynamic.parabolic χ := by
    rw [← (standardParabolicEndpoints F D.chart.G D.chart.reductive D.chart.T
      D.chart.i D.chart.maximal D.chart.ν D.chart.generic).1]
    exact (((standardParabolicOrder F D.chart.G D.chart.reductive D.chart.T D.chart.i
      D.chart.maximal D.chart.ν D.chart.generic).1 _ _ (Set.empty_subset _)
      (rootSet_subset D.chart.i D.chart.ν I)).1.mp (Set.empty_subset _)).trans hinc
  obtain ⟨J, hJ, e⟩ := (standardParabolicClassification F D.chart.G D.chart.reductive
    D.chart.T D.chart.i D.chart.maximal D.chart.ν D.chart.generic).1 χ hmin
  obtain ⟨K, hK⟩ := D.exists_face J hJ
  rw [← hK] at e
  rw [e] at hinc
  refine ⟨K, (rootSet_subset_iff D.chart.i D.chart.ν I K).mp ?_, ?_⟩
  · exact ((standardParabolicOrder F D.chart.G D.chart.reductive D.chart.T D.chart.i
      D.chart.maximal D.chart.ν D.chart.generic).1 _ _ (rootSet_subset D.chart.i D.chart.ν I)
      (rootSet_subset D.chart.i D.chart.ν K)).1.mpr hinc
  · ext g
    obtain ⟨y, rfl⟩ := D.equiv.surjective g
    rw [← hP, equiv_mem_standardAt, inv_one, one_mul, mul_one]
    change y ∈ (SubgroupFunctor.range p).carrier test ↔ _
    rw [hχ, e]

variable {D} {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E]

/-- A proper standard model of coatom type is maximal even in the order on point images. -/
theorem StandardModel.maximal {I : Finset D.chart.Roots} (M : D.StandardModel E I)
    (hI : IsCoatom I) (x : D.chart.X) :
    Maximal (fun Q => Q ∈ D.parabolics ∧ Q ≠ ⊤) (D.standardAt I x) := by
  refine ⟨⟨D.standardAt_mem I x, M.standardAt_ne_top x⟩, ?_⟩
  rintro P ⟨hP, hn⟩ hle
  obtain ⟨J, z, rfl⟩ := (D.mem_parabolics_iff P).mp hP
  have move (A : Finset D.chart.Roots) (w y : D.chart.X) :
      D.equiv y ∈ D.standardAt A (x⁻¹ * w) ↔ D.equiv (x * y * x⁻¹) ∈ D.standardAt A w := by
    simp only [equiv_mem_standardAt, mul_inv_rev, inv_inv, mul_assoc]
  have h : D.standardAt I 1 ≤ D.standardAt J (x⁻¹ * z) := by
    intro g hg
    obtain ⟨y, rfl⟩ := D.equiv.surjective g
    rw [move]
    apply hle
    rw [← move, inv_mul_cancel]
    exact hg
  obtain ⟨K, hK, he⟩ := D.exists_standard_of_le I (D.standardAt_mem J _) h
  have hKt : K ≠ ⊤ := by
    intro et
    rw [et, standardAt_top] at he
    apply hn
    apply top_unique
    intro g _
    obtain ⟨y, rfl⟩ := (D.conjugated x).surjective g
    change D.equiv (x * y * x⁻¹) ∈ _
    rw [← move, he]
    exact Subgroup.mem_top _
  have e := (eq_or_lt_of_le hK).resolve_right (fun lt => hKt (hI.2 _ lt))
  intro g hg
  obtain ⟨y, rfl⟩ := (D.conjugated x).surjective g
  change D.equiv (x * y * x⁻¹) ∈ _ at hg ⊢
  rw [← move, he, ← e] at hg
  rw [← move, inv_mul_cancel]
  exact hg

namespace StandardFlags
variable {Idx : Type v} [Fintype Idx] (B : D.StandardFlags E Idx)

/-- Stabilizing the subspaces indexed by `s`, including the empty flag. -/
def stabilizer (s : Set Idx) : Subgroup G := ⨅ i ∈ s, B.P i

theorem mem_stabilizer (s : Set Idx) (g : G) :
    g ∈ B.stabilizer s ↔ ∀ i ∈ s, g ∈ B.P i := by simp [stabilizer]

theorem standardAt_eq_stabilizer (I : Finset D.chart.Roots) (x : D.chart.X) :
    D.standardAt I x = conjugateSubgroup (D.equiv x) (B.stabilizer {i | I ⊆ B.face i}) := by
  ext g
  obtain ⟨y, rfl⟩ := (D.conjugated x).surjective g
  rw [mem_standardAt, mem_conjugateSubgroup, mem_stabilizer]
  change _ ↔ ∀ i, I ⊆ B.face i → (D.equiv x)⁻¹ * D.equiv (x * y * x⁻¹) * D.equiv x ∈ B.P i
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  have h : y ∈ parabolic D.chart.i D.chart.ν I ↔ D.equiv y ∈ D.standardAt I 1 := by
    rw [equiv_mem_standardAt, inv_one, one_mul, mul_one]
  obtain ⟨J, hJ⟩ := D.least_face (D.equiv y)
  rw [h, hJ]
  constructor
  · intro h i hi
    rw [← B.standardAt_face, hJ]
    exact h.trans hi
  · intro h a ha
    obtain ⟨f, hf⟩ := B.missing_bijection
    obtain ⟨i, rfl⟩ := f.surjective a
    by_contra hn
    have hi : I ⊆ B.face i := by
      intro b hb
      obtain ⟨j, rfl⟩ := f.surjective b
      exact (hf j i).mpr fun e => hn (e ▸ hb)
    have hm := h i hi
    rw [← B.standardAt_face, hJ] at hm
    exact (hf i i).mp (hm ha) rfl

theorem parabolic_iff (P : Subgroup G) :
    P ∈ D.parabolics ↔ ∃ (s : Set Idx) (g : G), P = conjugateSubgroup g (B.stabilizer s) := by
  rw [D.mem_parabolics_iff]
  constructor
  · rintro ⟨I, x, rfl⟩
    exact ⟨_, _, B.standardAt_eq_stabilizer I x⟩
  · rintro ⟨s, g, rfl⟩
    obtain ⟨x, rfl⟩ := D.equiv.surjective g
    obtain ⟨f, hf⟩ := B.missing_bijection
    let I := Finset.univ.filter (fun a => f.symm a ∉ s)
    have he : {i | I ⊆ B.face i} = s := by
      ext i
      change I ⊆ B.face i ↔ _
      constructor
      · intro hi
        by_contra hn
        exact (hf i i).mp (hi (by simp [I, hn])) rfl
      · intro hi a ha
        obtain ⟨j, rfl⟩ := f.surjective a
        have hn : j ∉ s := by simpa [I] using ha
        exact (hf j i).mpr fun e => hn (e.symm ▸ hi)
    exact ⟨I, x, by rw [B.standardAt_eq_stabilizer, he]⟩

theorem maximal_iff (P : Subgroup G) :
    Maximal (fun Q => Q ∈ D.parabolics ∧ Q ≠ ⊤) P ↔
      ∃ (i : Idx) (g : G), P = conjugateSubgroup g (B.P i) := by
  constructor
  · intro hP
    obtain ⟨I, x, rfl⟩ := (D.mem_parabolics_iff P).mp hP.1.1
    obtain hi | ⟨J, hJ, hIJ⟩ := eq_top_or_exists_le_coatom I
    · exact (hP.1.2 (by rw [hi, standardAt_top])).elim
    obtain ⟨i, rfl⟩ := B.covers J hJ
    have hle := D.standardAt_mono x hIJ
    have hrev := hP.2 ⟨D.standardAt_mem _ x, (B.atFace i).standardAt_ne_top x⟩ hle
    exact ⟨i, D.equiv x, (le_antisymm hle hrev).trans ((B.atFace i).standardAt_eq x)⟩
  · rintro ⟨i, g, rfl⟩
    obtain ⟨x, rfl⟩ := D.equiv.surjective g
    have h := (B.atFace i).maximal (B.isCoatom i) x
    rw [(B.atFace i).standardAt_eq] at h
    exact h

end StandardFlags
end Langlands.Endoscopy.CoTempered.RationalRealization
