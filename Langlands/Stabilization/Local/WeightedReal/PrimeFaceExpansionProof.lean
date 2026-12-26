import Langlands.Stabilization.Local.WeightedReal.PrimeFaceExpansion
import Langlands.LinearAlgebra.GMFamiliesSplittingProof
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilyGramVolume
import Langlands.LinearAlgebra.GMFamilySmoothDivision

/-! # Arthur's chamber inversion applied in every face space -/

noncomputable section

open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a b c : Submodule ℝ E} {Q K : Finset E}
  {d : Finset E → StrongDual ℝ a → ℂ}

namespace PrimeFace

theorem chamber (hR : IsRootSet R) (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a) :
    Q ∈ parabolics R (faceSpace R a Q) := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  rw [faceSpace_posSet_eq hR ha hq]
  exact mem_parabolics_iff.mpr ⟨q, isRegular_leviSpaceOf q, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem flat (hR : IsRootSet R) (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a) :
    IsLeviSpace R (faceSpace R a Q) := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  exact ⟨q, faceSpace_posSet_eq hR ha hq⟩

theorem subfaces (hR : IsRootSet R) (ha : IsLeviSpace R a) (hb : b ≤ a)
    (hle : faceSpace R a Q ≤ b) :
    (faces R b).filter (· ⊆ Q) = (faces R a).filter (· ⊆ Q) := by
  ext K
  simp only [Finset.mem_filter]
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  · obtain ⟨q, hq, he⟩ := mem_faces_iff.mp h.1
    exact mem_faces_iff.mpr ⟨q, hb hq, he⟩
  · obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp h.1
    refine mem_faces_iff.mpr ⟨q, hle (faceSpace_mono h.2 ?_), rfl⟩
    rw [faceSpace_posSet_eq hR ha hq]
    exact (isRegular_leviSpaceOf q).1

omit [FiniteDimensional ℝ E] in
theorem nested (hb : b ≤ a) (hle : faceSpace R a Q ≤ b) :
    faceSpace R b Q = faceSpace R a Q := by
  exact le_antisymm (inf_le_inf_right _ hb) (le_inf hle inf_le_right)

theorem restrict_nested (hb : b ≤ a) (hc : c ≤ b) (Λ : StrongDual ℝ a) :
    restrictParam b c (restrictParam a b Λ) = restrictParam a c Λ := by
  ext x
  rw [restrictParam_apply_inclusion hc, restrictParam_apply_inclusion hb,
    restrictParam_apply_inclusion (hc.trans hb)]
  rfl

private theorem extend_proj (hc : c ≤ b) (Λ : StrongDual ℝ a) :
    extendParam b a (paramProj b c (restrictParam a b Λ)) = paramProj a c Λ := by
  ext x
  change Λ (restrictedRoot a (restrictedRoot b (restrictedRoot c
    (restrictedRoot b (x : E) : E) : E) : E)) = Λ (restrictedRoot a (restrictedRoot c (x : E) : E))
  rw [restrictedRoot_nested hc]
  congr 2
  exact congrArg Subtype.val
    (b.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_, hc (restrictedRoot c (x : E)).prop⟩ : b))

theorem restrict_eq (hR : IsRootSet R) (ha : IsLeviSpace R a) (hd : IsFamily R a d)
    (hQ : Q ∈ faces R a) {P : Finset E} (hP : P ∈ parabolics R a) (h : Q ⊆ P)
    (Λ : StrongDual ℝ a) : famRestrict R a d Q Λ = d P (paramProj a (faceSpace R a Q) Λ) := by
  have he : ∃ S ∈ parabolics R a, Q ⊆ S := ⟨P, hP, h⟩
  rw [famRestrict, dite_eq_left he]
  exact family_eq_of_coarse_chamber hR (faceSpace_le Q) hd (chamber hR ha hQ)
    he.choose_spec.1 hP he.choose_spec.2 h (restrictParam a _ Λ)

theorem induced_restrict (hR : IsRootSet R) (ha : IsLeviSpace R a) (hd : IsFamily R a d)
    (hb : b ≤ a) (hQ : Q ∈ faces R a) (hle : faceSpace R a Q ≤ b) (Λ : StrongDual ℝ a) :
    famRestrict R b (inducedFamily R b a d) Q (restrictParam a b Λ) = famRestrict R a d Q Λ := by
  have he := exists_fine_parabolic_extension hle (chamber hR ha hQ)
  obtain ⟨P, hp, h⟩ := exists_fine_parabolic_extension hb he.choose_spec.1
  rw [famRestrict, dite_eq_left he, nested hb hle,
    inducedFamily_eq_of_extension hR hb hd he.choose_spec.1 hp h, extend_proj hle,
    restrict_eq hR ha hd hQ hp (he.choose_spec.2.trans h)]

theorem induced_prime (hR : IsRootSet R) (ha : IsLeviSpace R a) (hd : IsFamily R a d)
    (hb : b ≤ a) (hle : faceSpace R a Q ≤ b) (Λ : StrongDual ℝ a) :
    dPrime R b (inducedFamily R b a d) Q (restrictParam a b Λ) = dPrime R a d Q Λ := by
  unfold dPrime
  rw [subfaces hR ha hb hle]
  refine Finset.sum_congr rfl fun K hk => ?_
  obtain ⟨hk, h⟩ := Finset.mem_filter.mp hk
  have hk' := (faceSpace_mono h).trans hle
  rw [nested hb hle, nested hb hk', induced_restrict hR ha hd hb hk hk',
    restrict_nested hb hle, restrict_nested hb hk']

theorem prime_proj (Λ : StrongDual ℝ a) (h : K ⊆ Q) :
    dPrime R a d K (paramProj a (faceSpace R a Q) Λ) = dPrime R a d K Λ := by
  unfold dPrime
  refine Finset.sum_congr rfl fun S hs => ?_
  have ht := (Finset.mem_filter.mp hs).2.trans h
  rw [famRestrict_paramProj Λ d ht, restrictParam_paramProj (faceSpace_le Q) (faceSpace_mono h),
    restrictParam_paramProj (faceSpace_le Q) (faceSpace_mono ht)]

private def singleChamber (a : Submodule ℝ E) (Q S : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  if S = Q then theta a S Λ else 0

private theorem single_zero {S : Finset E} {v : a} (hv : v ∈ simpleRoots a S)
    {Λ : StrongDual ℝ a} (hΛ : Λ v = 0) : singleChamber a Q S Λ = 0 := by
  unfold singleChamber
  split
  · unfold theta thetaOf
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨v, hv⟩ : simpleRoots a S)) (by simp [hΛ])
  · rfl

private theorem single_family : IsFamily R a (singleChamber a Q) := by
  constructor
  · intro S _
    unfold singleChamber
    by_cases h : S = Q
    · simp only [ite_eq_left h, theta, thetaOf]
      apply ContDiff.mul contDiff_const
      refine contDiff_prod fun i _ => ?_
      let l : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (i : a)
      exact contDiff_imaginaryFactor (V := StrongDual ℝ a) l
    · simp only [ite_eq_right h]
      exact contDiff_const
  · intro S _ T _ v hv Λ hΛ
    rw [single_zero hv.1 hΛ, single_zero hv.2.1 (by rw [map_neg, hΛ, neg_zero])]

private theorem single_sum (hQ : Q ∈ parabolics R a) (Λ : StrongDual ℝ a)
    (hΛ : theta a Q Λ ≠ 0) : cM R a (familyMul a (singleChamber a Q) d) Λ = d Q Λ := by
  unfold cM familyMul
  rw [Finset.sum_eq_single_of_mem Q hQ]
  · simp only [singleChamber, ite_true]
    field_simp
  · intro S _ h
    simp [singleChamber, h]

private theorem single_face (hR : IsRootSet R) (hQ : Q ∈ parabolics R a)
    (hK : K ∈ faces R a) (Λ : StrongDual ℝ a) :
    cQM R a (singleChamber a Q) K Λ =
      if K ⊆ Q then theta a Q Λ * (theta a (Q ∩ leviRoots R K) Λ)⁻¹ else 0 := by
  rw [cQM_eq_sum_chambers hR hK, Finset.sum_filter, Finset.sum_eq_single_of_mem Q hQ]
  · simp [singleChamber]
  · intro S _ h
    simp [singleChamber, h]

private def Generic (a : Submodule ℝ E) (p : StrongDual ℝ a → Prop) : Prop :=
  ∃ Z : Finset a, (0 : a) ∉ Z ∧ ∀ Λ : StrongDual ℝ a, (∀ z ∈ Z, Λ z ≠ 0) → p Λ

private theorem chamber_expansion (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) (hQ : Q ∈ parabolics R a) :
    Generic a fun Λ => theta a Q Λ ≠ 0 →
      d Q Λ = ∑ K ∈ (faces R a).filter (· ⊆ Q),
        theta a Q Λ * (theta a (Q ∩ leviRoots R K) Λ)⁻¹ * dPrime R a d K Λ := by
  obtain ⟨Z, hz, he⟩ := splittingFormula R a hR ha (singleChamber a Q) d single_family hd
  refine ⟨Z, hz, fun Λ hΛ hθ => ?_⟩
  rw [← single_sum (d := d) hQ Λ hθ, he Λ hΛ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun K hk => ?_
  rw [single_face hR hQ hk]
  split
  · rw [prime_proj Λ (Finset.Subset.refl K)]
  · exact zero_mul _

omit [FiniteDimensional ℝ E] in
private theorem Generic.imp {p q : StrongDual ℝ a → Prop} (hp : Generic a p)
    (h : ∀ Λ, p Λ → q Λ) : Generic a q := by
  obtain ⟨Z, hz, he⟩ := hp
  exact ⟨Z, hz, fun Λ hΛ => h Λ (he Λ hΛ)⟩

omit [FiniteDimensional ℝ E] in
private theorem Generic.and {p q : StrongDual ℝ a → Prop} (hp : Generic a p)
    (hq : Generic a q) : Generic a fun Λ => p Λ ∧ q Λ := by
  obtain ⟨Z, hz, he⟩ := hp
  obtain ⟨W, hw, hf⟩ := hq
  exact ⟨Z ∪ W, by simp [hz, hw], fun Λ hΛ =>
    ⟨he Λ (fun _ h => hΛ _ (Finset.mem_union_left _ h)),
     hf Λ (fun _ h => hΛ _ (Finset.mem_union_right _ h))⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem generic_all {ι : Type*} (s : Finset ι) (p : ι → StrongDual ℝ a → Prop)
    (h : ∀ i ∈ s, Generic a (p i)) : Generic a fun Λ => ∀ i ∈ s, p i Λ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert i s _ ih =>
    refine ((h i (Finset.mem_insert_self ..)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).imp ?_
    intro Λ hΛ
    simpa only [Finset.forall_mem_insert] using hΛ

private theorem Generic.restrict {p : StrongDual ℝ b → Prop} (hp : Generic b p) (hb : b ≤ a) :
    Generic a fun Λ => p (restrictParam a b Λ) := by
  obtain ⟨Z, hz, he⟩ := hp
  refine ⟨Z.image (Submodule.inclusion hb), ?_, fun Λ hΛ => he _ fun z h => ?_⟩
  · intro h
    obtain ⟨z, h, heq⟩ := Finset.mem_image.mp h
    have : z = 0 := Subtype.ext (congrArg (fun x : a => (x : E)) heq)
    exact hz (this ▸ h)
  · rw [restrictParam_apply_inclusion hb]
    exact hΛ _ (Finset.mem_image_of_mem _ h)

omit [FiniteDimensional ℝ E] in
private theorem generic_product {ι : Type*} [Fintype ι] {v : ι → a} (hv : LinearIndependent ℝ v) :
    Generic a fun Λ => thetaOf a v Λ ≠ 0 := by
  refine ⟨Finset.univ.image v, ?_, fun Λ hΛ => ?_⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hv.ne_zero i hi
  · have h : gramVolume (fun i => (v i : E)) ≠ 0 :=
      ((gramVolume_pos_iff v).mpr hv).ne'
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr h)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (hΛ _ (Finset.mem_image_of_mem v hi)))

omit [FiniteDimensional ℝ E] in
private theorem dual_independent {ι : Type*} [Fintype ι] {v : ι → a}
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (gramDual v) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg j => ?_
  have h := congrArg (fun x : a => ⟪x, v j⟫) hg
  simp only [sum_inner, real_inner_smul_left, inner_gramDual v hv, inner_zero_left] at h
  simpa [Matrix.one_apply] using h

private theorem generic_theta (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hQ : Q ∈ parabolics R a) :
    Generic a fun Λ => theta a Q Λ ≠ 0 ∧ thetaHat Q Λ ≠ 0 := by
  have hi := simpleRoots_independent hR ha hQ
  refine ((generic_product hi).and (generic_product (dual_independent hi))).imp fun Λ h => ?_
  rw [thetaHat_eq_thetaOf_gramDual]
  exact h

private theorem generic_face (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) (hQ : Q ∈ faces R a) :
    Generic a fun Λ =>
      let b := faceSpace R a Q
      let μ := restrictParam a b Λ
      let F := (faces R a).filter (· ⊆ Q)
      Λ ∈ primeRegular R a Q ∧
      (∀ K ∈ F, theta b (Q ∩ leviRoots R K) μ ≠ 0) ∧
      famRestrict R a d Q Λ =
        ∑ K ∈ F, theta b Q μ * (theta b (Q ∩ leviRoots R K) μ)⁻¹ * dPrime R a d K Λ := by
  let b := faceSpace R a Q
  have hb : b ≤ a := faceSpace_le Q
  have hc := chamber hR ha hQ
  have hf := flat hR ha hQ
  have hs : (faces R b).filter (· ⊆ Q) = (faces R a).filter (· ⊆ Q) :=
    subfaces hR ha hb le_rfl
  have hden : Generic a fun Λ => ∀ K ∈ (faces R a).filter (· ⊆ Q),
      (theta b (Q ∩ leviRoots R K) (restrictParam a b Λ) ≠ 0 ∧
       thetaHat (Q ∩ leviRoots R K) (restrictParam a b Λ) ≠ 0) ∧
      theta (faceSpace R a K) K (restrictParam a (faceSpace R a K) Λ) ≠ 0 := by
    refine generic_all _ _ fun K hk => ?_
    have hk' := (Finset.mem_filter.mp hk).1
    rw [← hs] at hk
    have hk'' := (Finset.mem_filter.mp hk).1
    refine Generic.and ((generic_theta (isRootSet_leviRoots hR hk'')
      (isLeviSpace_leviRoots_of_mem_faces hR hf hk'')
      (inter_leviRoots_mem_parabolics hc)).restrict hb) ?_
    exact ((generic_theta hR (flat hR ha hk') (chamber hR ha hk')).restrict
      (faceSpace_le K)).imp fun _ h => h.1
  have he := chamber_expansion hR hf (isFamily_inducedFamily hR hb hd) hc
  refine (hden.and (((generic_theta hR hf hc).and he).restrict hb)).imp ?_
  rintro Λ ⟨h1, h2, h3⟩
  refine ⟨fun K hk => ⟨(h1 K hk).1.2, (h1 K hk).2⟩, fun K hk => (h1 K hk).1.1, ?_⟩
  obtain ⟨P, hp, h⟩ := exists_fine_parabolic_extension hb hc
  have hx := h3 h2.1
  rw [inducedFamily_eq_of_extension hR hb hd hc hp h, hs] at hx
  rw [restrict_eq hR ha hd hQ hp h]
  refine hx.trans (Finset.sum_congr rfl fun K hk => ?_)
  rw [induced_prime hR ha hd hb (faceSpace_mono (Finset.mem_filter.mp hk).2)]

end PrimeFace

open PrimeFace in
theorem primeFaceExpansion (R : Finset E) (a : Submodule ℝ E)
    (d : Finset E → StrongDual ℝ a → ℂ) : PrimeFaceExpansionStatement R a d := by
  intro hR ha hd
  exact generic_all (faces R a) _ (fun _ hQ => generic_face hR ha hd hQ)

end Langlands.Stabilization.Local.WeightedReal
