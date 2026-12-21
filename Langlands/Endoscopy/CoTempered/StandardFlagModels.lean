import Langlands.Endoscopy.CoTempered.RationalParabolics
import Langlands.GroupScheme.Rational.StandardParabolicIntersections
import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof
import Langlands.GroupScheme.Rational.CocharacterStandardFace

/-! # Recognizing all standard maximal types by separating flags -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Aubert.General.RationalPointFamily
universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    (D : RationalRealization F G)

theorem root_card_le_rank : Fintype.card D.chart.Roots ≤ splitTorusRank D.chart.T := by
  have h := (standardLeviCentralDirections.1 F D.chart.G D.chart.reductive D.chart.T D.chart.i
    D.chart.maximal D.chart.ν D.chart.generic (simpleRelativeRoots D.chart.i D.chart.ν)
    (Set.Subset.refl _)).2.2.2.2
  change _ + Nat.card D.chart.Roots = _ at h
  rw [Nat.card_eq_fintype_card] at h
  omega

theorem standardAt_inter (x : D.chart.X) (I J : Finset D.chart.Roots) :
    D.standardAt (I ∩ J) x = D.standardAt I x ⊓ D.standardAt J x := by
  have h : rootSet D.chart.i D.chart.ν (I ∩ J) =
      rootSet D.chart.i D.chart.ν I ∩ rootSet D.chart.i D.chart.ν J := by
    unfold rootSet
    rw [Finset.coe_inter, Set.image_inter Subtype.val_injective]
  have he : parabolic D.chart.i D.chart.ν (I ∩ J) =
      parabolic D.chart.i D.chart.ν I ⊓ parabolic D.chart.i D.chart.ν J := by
    change (standardParabolic D.chart.i D.chart.ν (rootSet D.chart.i D.chart.ν (I ∩ J))).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))) = _
    rw [h, standardParabolic_inter D.chart.i D.chart.ν D.chart.reductive D.chart.maximal
      D.chart.generic _ _ (rootSet_subset _ _ _) (rootSet_subset _ _ _)]
    rfl
  rw [standardAt, he]
  rfl

/-- The least standard face containing a point is obtained by minimizing cardinality. -/
theorem least_face (g : G) :
    ∃ I : Finset D.chart.Roots, ∀ J, g ∈ D.standardAt J 1 ↔ I ⊆ J := by
  let s := {I : Finset D.chart.Roots | g ∈ D.standardAt I 1}
  have hs : s.Nonempty := ⟨⊤, by
    change g ∈ D.standardAt ⊤ 1
    rw [standardAt_top]
    exact Subgroup.mem_top _⟩
  obtain ⟨I, hI, hmin⟩ := Set.exists_min_image s Finset.card (Set.toFinite s) hs
  refine ⟨I, fun J => ⟨fun hJ => ?_, fun h => D.standardAt_mono 1 h hI⟩⟩
  have hIJ : I ∩ J ∈ s := by
    change g ∈ D.standardAt (I ∩ J) 1
    rw [standardAt_inter]
    exact ⟨hI, hJ⟩
  have e := Finset.eq_of_subset_of_card_le (show I ∩ J ⊆ I from Finset.inter_subset_left) (hmin _ hIJ)
  exact (show I ⊆ I ∩ J from e.ge).trans Finset.inter_subset_right

variable (E : Type u) [Field E] [TopologicalSpace E] [Algebra F E]

/-- A family of standard candidates, with a point missing just each indicated stabilizer.
The number of flags need only bound the number of simple roots from above. -/
structure StandardFlags (Idx : Type v) [Fintype Idx] where
  P : Idx → Subgroup G
  L : ∀ i, ClassicalLevi E (P i)
  model : ∀ i, (L i).DynamicModel D
  weight : Idx → cocharacterLattice D.chart.T
  factor : ∀ i, (model i).χ = CommGroupScheme.groupHom (weight i) ≫ D.chart.i
  contains : ∀ i, Dynamic.parabolic (CommGroupScheme.groupHom D.chart.ν ≫ D.chart.i) ≤
    Dynamic.parabolic (model i).χ
  separate : ∀ i, ∃ g : G, ∀ j, g ∈ P j ↔ i ≠ j
  bound : Fintype.card D.chart.Roots ≤ Fintype.card Idx

namespace StandardFlags
variable {D E} {Idx : Type v} [Fintype Idx] (B : D.StandardFlags E Idx)

/-- Simple roots annihilated by the flag weight. -/
def face (i : Idx) : Finset D.chart.Roots :=
  Finset.univ.filter fun α => latticePairing D.chart.T α.val (B.weight i) = 0

theorem standard (i : Idx) :
    IsStandardCocharacter D.chart.i D.chart.ν (rootSet D.chart.i D.chart.ν (B.face i))
      (B.weight i) := by
  have he : rootSet D.chart.i D.chart.ν (B.face i) =
      simpleRootFace D.chart.i D.chart.ν (B.weight i) := by
    ext a
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨β.property, (Finset.mem_filter.mp hβ).2⟩
    · intro ha
      exact ⟨⟨a, ha.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩
  rw [he]
  have hin := B.contains i
  rw [B.factor] at hin
  exact isStandardCocharacter_simpleRootFace D.chart.i D.chart.ν fun _ ha =>
    pairing_nonneg_of_parabolic_le D.chart.i D.chart.ν
      (fun ζ eta => (relativeRootSignInclusions F D.chart.G D.chart.reductive D.chart.T
        D.chart.i D.chart.maximal ζ eta).1.mp) hin
      (simpleRelativeRoots_subset_positive D.chart.i D.chart.ν ha)

def atFace (i : Idx) : D.StandardModel E (B.face i) := by
  obtain ⟨hP, hM, hU⟩ := (standardCocharacter F D.chart.G D.chart.reductive D.chart.T
    D.chart.i D.chart.maximal D.chart.ν D.chart.generic _
    (rootSet_subset D.chart.i D.chart.ν (B.face i))).2 _ (B.standard i)
  rw [← B.factor] at hP hM hU
  refine ⟨B.P i, ?_, B.L i, B.model i, ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := B.separate i
    intro h
    exact ((hg i).mp (by rw [h]; exact Subgroup.mem_top _)) rfl
  · intro y
    refine Iff.trans ?_ ((B.model i).pointP y)
    rw [← hP]
  · intro y
    refine Iff.trans ?_ ((B.model i).pointM y)
    rw [← hM]
  · intro y
    refine Iff.trans ?_ ((B.model i).pointU y)
    rw [← hU]

theorem standardAt_face (i : Idx) : D.standardAt (B.face i) 1 = B.P i := by
  rw [(B.atFace i).standardAt_eq, map_one]
  ext g
  rw [Aubert.General.mem_conjugateSubgroup]
  change _ ∈ B.P i ↔ _
  simp

theorem exists_missing (i : Idx) :
    ∃ a : D.chart.Roots, a ∉ B.face i ∧ ∀ j, i ≠ j → a ∈ B.face j := by
  obtain ⟨g, hg⟩ := B.separate i
  obtain ⟨I, hI⟩ := D.least_face g
  have he (j : Idx) : I ⊆ B.face j ↔ i ≠ j := by
    rw [← hI, B.standardAt_face, hg]
  obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp (mt (he i).mp (by simp))
  exact ⟨a, hna, fun j h => (he j).mpr h ha⟩

/-- The missing roots are distinct, and the rank bound makes them exhaustive. -/
theorem missing_bijection :
    ∃ a : Idx ≃ D.chart.Roots, ∀ i j, a i ∈ B.face j ↔ i ≠ j := by
  choose a ha hmem using B.exists_missing
  have hi : Function.Injective a := by
    intro i j e
    by_contra h
    exact ha j (e ▸ hmem i j h)
  have hs : Function.Surjective a := by
    by_contra h
    exact (not_lt_of_ge B.bound) (Fintype.card_lt_of_injective_not_surjective a hi h)
  refine ⟨Equiv.ofBijective a ⟨hi, hs⟩, fun i j => ⟨?_, hmem i j⟩⟩
  rintro h rfl
  exact ha i h

theorem isCoatom (i : Idx) : IsCoatom (B.face i) := by
  obtain ⟨a, ha⟩ := B.missing_bijection
  refine ⟨fun h => (ha i i).mp (by rw [h]; exact Finset.mem_univ _) rfl, ?_⟩
  intro J hJ
  have hi : a i ∈ J := by
    by_contra hn
    apply hJ.not_ge
    intro b hb
    obtain ⟨j, rfl⟩ := a.surjective b
    exact (ha j i).mpr (fun e => hn (e ▸ hb))
  apply Finset.eq_univ_of_forall
  intro b
  obtain ⟨j, rfl⟩ := a.surjective b
  by_cases e : j = i
  · exact e.symm ▸ hi
  exact hJ.le ((ha j i).mpr e)

theorem covers (J : Finset D.chart.Roots) (hJ : IsCoatom J) : ∃ i, B.face i = J := by
  obtain ⟨a, ha⟩ := B.missing_bijection
  obtain ⟨b, hb⟩ := not_forall.mp (fun h => hJ.1 (Finset.eq_univ_of_forall h))
  obtain ⟨i, rfl⟩ := a.surjective b
  have h : J ≤ B.face i := by
    intro c hc
    obtain ⟨j, rfl⟩ := a.surjective c
    exact (ha j i).mpr (fun e => hb (e ▸ hc))
  exact ⟨i, (eq_or_lt_of_le h).elim Eq.symm (fun lt => ((B.isCoatom i).1 (hJ.2 _ lt)).elim)⟩

/-- Choose the flag omitting the root of each standard coatom. -/
def coatomModels : D.CoatomModels E := fun J hJ =>
  (B.covers J hJ).choose_spec ▸ B.atFace (B.covers J hJ).choose

end StandardFlags
end Langlands.Endoscopy.CoTempered.RationalRealization
