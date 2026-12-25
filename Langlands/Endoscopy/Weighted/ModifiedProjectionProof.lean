import Langlands.Endoscopy.Weighted.ModifiedProjection
import Langlands.Endoscopy.Weighted.RootWeightProof
import Langlands.Endoscopy.Weighted.WeightFaceRestriction

/-! # Projection and restriction of a modified chamber family: proofs -/

noncomputable section
open Classical Filter Topology
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Type} [Fintype Ω]

/-- The zero heights have positive orthogonal negatives. -/
private lemma isPositiveOrthogonalSet_neg_zero (R : Finset E) (a : Submodule ℝ E) :
    IsPositiveOrthogonalSet R a (-(0 : Finset E → a)) :=
  fun _ _ _ _ _ _ => ⟨0, le_rfl, by simp⟩

/-- Nonnegative symmetric shifts keep the negatives positive orthogonal: they differ from the
one-sided shifts of `RootHullStatement` by a common translation. -/
private lemma isPositiveOrthogonalSet_neg_modified {R : Finset E} {a : Submodule ℝ E}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) {H : Finset E → a}
    (hH : IsPositiveOrthogonalSet R a (-H)) {α : Ω → E} (hα : ∀ i, α i ∈ R) {t : Ω → ℝ}
    (ht : ∀ i, 0 ≤ t i) : IsPositiveOrthogonalSet R a (-(modified a H α t)) := by
  have hpos := ((rootHull E R a hR ha H hH Ω α hα t).2 ht).1
  intro S hS S' hS' v hv
  obtain ⟨r, hr, he⟩ := hpos S hS S' hS' v hv
  refine ⟨r, hr, ?_⟩
  rw [← he]
  simp only [Pi.neg_apply, modified_eq_add_moved]
  abel

/-- A signed parameter splits the symmetric shift into a shift by a first parameter and a shift
of the zero heights by a second one. -/
private lemma modified_split (a : Submodule ℝ E) (H : Finset E → a) (α : Ω → E)
    {t tp tn : Ω → ℝ} (h : ∀ i, t i = tp i - tn i) :
    modified a H α t = modified a H α tp - modified a 0 α tn := by
  funext P
  simp only [modified, Pi.sub_apply, Pi.zero_apply, h, sub_div, sub_smul,
    Finset.sum_sub_distrib]
  abel

/-- At a regular point `h` of `b`, a chamber of `a` above the positive roots at `h` takes the
root `α` with the sign that `h` gives to `β`, whenever the projection of `α` to `b` is a
nonnegative multiple of that of `β` and is nonzero. -/
private lemma smul_restrictedRoot_sign {R' R : Finset E} {b a : Submodule ℝ E}
    (hR : IsRootSet R) {h : E} (hh : IsRegular R' b h) {S : Finset E}
    (hS : S ∈ parabolics R a) (hsub : posSet R h ⊆ S) {β α : E} {c : ℝ} (hβ : β ∈ R')
    (hα : α ∈ R) (hc : 0 ≤ c) (hpr : restrictedRoot b α = c • restrictedRoot b β) :
    c • restrictedRoot b (if β ∈ posSet R' h then β else -β) =
      restrictedRoot b (if α ∈ S then α else -α) := by
  have hneg (γ : E) : restrictedRoot b (-γ) = -restrictedRoot b γ := map_neg _ γ
  have hL : c • restrictedRoot b (if β ∈ posSet R' h then β else -β) =
      if β ∈ posSet R' h then restrictedRoot b α else -restrictedRoot b α := by
    split_ifs <;> simp [hneg, hpr]
  have hR' : restrictedRoot b (if α ∈ S then α else -α) =
      if α ∈ S then restrictedRoot b α else -restrictedRoot b α := by
    split_ifs <;> simp [hneg]
  rw [hL, hR']
  by_cases h0 : restrictedRoot b α = 0
  · simp [h0]
  have hc0 : 0 < c := by
    refine lt_of_le_of_ne hc fun hc' => h0 ?_
    rw [hpr, ← hc', zero_smul]
  have hβ0 : restrictedRoot b β ≠ 0 := fun h' => h0 (by rw [hpr, h', smul_zero])
  have hβh : ⟪β, h⟫ ≠ 0 := hh.2 β hβ hβ0
  have hαh : ⟪α, h⟫ = c * ⟪β, h⟫ := by
    rw [← inner_restrictedRoot hh.1, hpr, Submodule.coe_smul, real_inner_smul_left,
      inner_restrictedRoot hh.1]
  obtain ⟨p, -, rfl⟩ := mem_parabolics_iff.mp hS
  have hiff : β ∈ posSet R' h ↔ α ∈ posSet R p := by
    rcases hβh.lt_or_gt with hn | hp
    · have hαn : ⟪-α, h⟫ > 0 := by
        rw [inner_neg_left, hαh]
        nlinarith
      have hmem : -α ∈ posSet R p := hsub (mem_posSet.mpr ⟨neg_mem_rootSet hR hα, hαn⟩)
      have hαp : ¬ 0 < ⟪α, p⟫ := by
        have := (mem_posSet.mp hmem).2
        rw [inner_neg_left] at this
        linarith
      constructor
      · intro hm
        exact absurd (mem_posSet.mp hm).2 (by linarith)
      · intro hm
        exact absurd (mem_posSet.mp hm).2 hαp
    · have hαp : 0 < ⟪α, h⟫ := by
        rw [hαh]
        positivity
      exact iff_of_true (mem_posSet.mpr ⟨hβ, hp⟩) (hsub (mem_posSet.mpr ⟨hα, hαp⟩))
  by_cases hm : α ∈ posSet R p
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (fun h' => hm (hiff.mp h')), ite_eq_right hm]

/-- The shifts by roots with proportional projections preserve `HeightsUnder`, for every
signed parameter. -/
private lemma heightsUnder_modified {R' R : Finset E} {b a : Submodule ℝ E} (hR : IsRootSet R)
    (hba : b ≤ a) {H' : Finset E → b} {H : Finset E → a} (hunder : HeightsUnder R' R b a H' H)
    {β α : Ω → E} {c : Ω → ℝ} (hproj : ProjectsRoots R' R b β α c) (t : Ω → ℝ) :
    HeightsUnder R' R b a (modified b H' β (c * t)) (modified a H α t) := by
  intro h hh S hS hsub
  have hterm (i : Ω) : ((c * t) i / 2) • restrictedRoot b (if β i ∈ posSet R' h then β i else -β i) =
      (t i / 2) • restrictedRoot b (if α i ∈ S then α i else -α i) := by
    obtain ⟨hβ, hα, hc, hpr⟩ := hproj i
    rw [← smul_restrictedRoot_sign hR hh hS hsub hβ hα hc hpr, smul_smul, Pi.mul_apply]
    congr 1
    ring
  have hproj_a (γ : E) : b.starProjection (restrictedRoot a γ : E) = (restrictedRoot b γ : E) := by
    simp only [restrictedRoot, Submodule.coe_orthogonalProjectionOnto_apply]
    exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hba) γ
  simp only [modified, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, map_sub, map_sum,
    map_smul, hproj_a, ← hunder h hh S hS hsub]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (fun v : b => (v : E)) (hterm i)
  simpa using this

private lemma heightsUnder_zero (R' R : Finset E) (b a : Submodule ℝ E) :
    HeightsUnder R' R b a 0 0 := by
  intro h _ S _ _
  simp

/-- **Projection of modified heights.** Split each parameter into its positive and negative
parts: the positive parts shift the original heights and the negative parts shift the zero
heights, on both arrangements at once. -/
theorem projectModification : ProjectModificationStatement.{u} := by
  intro E _ _ _ R' R b a hR' hb hR ha hba H' H hH' hH hunder Ω _ β α c hproj t
  let tp : Ω → ℝ := fun i => max (t i) 0
  let tn : Ω → ℝ := fun i => max (-t i) 0
  have htp (i : Ω) : 0 ≤ tp i := le_max_right _ _
  have htn (i : Ω) : 0 ≤ tn i := le_max_right _ _
  have hsplit (i : Ω) : t i = tp i - tn i := (max_zero_sub_max_neg_zero_eq_self (t i)).symm
  have hβ (i : Ω) : β i ∈ R' := (hproj i).1
  have hα (i : Ω) : α i ∈ R := (hproj i).2.1
  have hc (i : Ω) : 0 ≤ c i := (hproj i).2.2.1
  refine ⟨modified b H' β (c * tp), modified b 0 β (c * tn), modified a H α tp,
    modified a 0 α tn,
    isPositiveOrthogonalSet_neg_modified hR' hb hH' hβ fun i => mul_nonneg (hc i) (htp i),
    isPositiveOrthogonalSet_neg_modified hR' hb (isPositiveOrthogonalSet_neg_zero R' b) hβ
      fun i => mul_nonneg (hc i) (htn i),
    isPositiveOrthogonalSet_neg_modified hR ha hH hα htp,
    isPositiveOrthogonalSet_neg_modified hR ha (isPositiveOrthogonalSet_neg_zero R a) hα htn,
    heightsUnder_modified hR hba hunder hproj tp,
    heightsUnder_modified hR hba (heightsUnder_zero R' R b a) hproj tn,
    modified_split b H' β fun i => ?_, modified_split a H α hsplit⟩
  simp only [Pi.mul_apply, hsplit i, mul_sub]

/-- **Restriction of a signed comparison to faces.** Both decompositions restrict to the faces
`posSet R' x` and `posSet R x`, by `isPositiveOrthogonalSet_face` and
`HeightsUnder.simultaneous_face`. -/
theorem restrictProjection : RestrictProjectionStatement.{u} := by
  intro E _ _ _ R' R b a hR' hb hR ha hba H' H hsigned x hx
  obtain ⟨U', V', U, V, hU', hV', hU, hV, hUU, hVV, rfl, rfl⟩ := hsigned
  have hQ' : posSet R' x ∈ faces R' b := mem_faces_iff.mpr ⟨x, hx, rfl⟩
  have hQ : posSet R x ∈ faces R a := mem_faces_iff.mpr ⟨x, hba hx, rfl⟩
  exact ⟨fun S => U' (posSet R' x ∪ S), fun S => V' (posSet R' x ∪ S),
    fun S => U (posSet R x ∪ S), fun S => V (posSet R x ∪ S),
    isPositiveOrthogonalSet_face hR' hQ' hU', isPositiveOrthogonalSet_face hR' hQ' hV',
    isPositiveOrthogonalSet_face hR hQ hU, isPositiveOrthogonalSet_face hR hQ hV,
    hUU.simultaneous_face hR' hR hba hx, hVV.simultaneous_face hR' hR hba hx, rfl, rfl⟩

/-- **Restriction of modified heights to a face.** On the chambers of the Levi of `Q`, the
restricted modification differs from the modification by the retained roots by a constant
vector, which does not change the weight. -/
theorem restrictModification : RestrictModificationStatement.{u} := by
  intro E _ _ _ R a hR ha H hH Ω _ α hα t Q hQ
  have hRQ : IsRootSet (leviRoots R Q) := isRootSet_leviRoots hR hQ
  have haQ : IsLeviSpace (leviRoots R Q) a := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have hHQ : IsPositiveOrthogonalSet (leviRoots R Q) a (-(fun S => H (Q ∪ S))) :=
    isPositiveOrthogonalSet_face hR hQ hH
  have hαr (i : retained R Q α) : α i.val ∈ leviRoots R Q := (Finset.mem_filter.mp i.2).2
  have hfam := (rootHull E (leviRoots R Q) a hRQ haQ _ hHQ _ (fun i : retained R Q α => α i.val)
    hαr (fun i => t i.val)).1
  set G := modified a (fun S => H (Q ∪ S)) (fun i : retained R Q α => α i.val)
    (fun i => t i.val) with hG
  let z : a := -∑ i ∈ Finset.univ.filter (fun i => α i ∉ leviRoots R Q),
    (t i / 2) • restrictedRoot a (if α i ∈ Q then α i else -α i)
  have hshift : ∀ S ∈ parabolics (leviRoots R Q) a, modified a H α t (Q ∪ S) = z + G S := by
    intro S hS
    have hSR : S ⊆ leviRoots R Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hret : ∀ i ∈ retained R Q α,
        (t i / 2) • restrictedRoot a (if α i ∈ Q ∪ S then α i else -α i) =
          (t i / 2) • restrictedRoot a (if α i ∈ S then α i else -α i) := by
      intro i hi
      have hQi : α i ∉ Q := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2.1
      have hiff : α i ∈ Q ∪ S ↔ α i ∈ S := by
        rw [Finset.mem_union]
        exact or_iff_right hQi
      by_cases hm : α i ∈ S
      · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
      · rw [ite_eq_right (fun h' => hm (hiff.mp h')), ite_eq_right hm]
    have hout : ∀ i ∈ Finset.univ.filter (fun i => α i ∉ leviRoots R Q),
        (t i / 2) • restrictedRoot a (if α i ∈ Q ∪ S then α i else -α i) =
          (t i / 2) • restrictedRoot a (if α i ∈ Q then α i else -α i) := by
      intro i hi
      have hi' : α i ∉ leviRoots R Q := (Finset.mem_filter.mp hi).2
      have hiff : α i ∈ Q ∪ S ↔ α i ∈ Q := by
        rw [Finset.mem_union]
        exact or_iff_left fun h' => hi' (hSR h')
      by_cases hm : α i ∈ Q
      · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
      · rw [ite_eq_right (fun h' => hm (hiff.mp h')), ite_eq_right hm]
    rw [hG, modified, modified,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => α i ∈ leviRoots R Q)]
    rw [Finset.sum_congr rfl hout]
    rw [show (Finset.univ.filter fun i => α i ∈ leviRoots R Q) = retained R Q α from rfl,
      Finset.sum_congr rfl hret, ← Finset.sum_coe_sort (retained R Q α)]
    simp only [z]
    abel
  have hlim := ((rayFormula E (leviRoots R Q) a hRQ haQ).2 G hfam).1
  have : (𝓝[weightRegular (leviRoots R Q) a] (0 : StrongDual ℝ a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hRQ haQ 0)
  have hc : Continuous fun Λ : StrongDual ℝ a => Complex.exp (-(Complex.I * (Λ z : ℂ))) := by
    fun_prop
  have he := ((hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := weightRegular (leviRoots R Q) a))).mul hlim
  simp only [zero_apply, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, one_mul] at he
  exact (he.congr fun Λ => (cM_heightFamily_shift hshift Λ).symm).limUnder_eq

/-- **MW II.1.5, projection and restriction of a modified chamber family.** -/
theorem modifiedProjection : ModifiedProjectionStatement.{u} :=
  ⟨projectModification, restrictProjection, restrictModification⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
