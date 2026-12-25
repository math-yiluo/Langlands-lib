import Langlands.Endoscopy.Weighted.WeightVariation
import Langlands.Endoscopy.Weighted.ChamberWeightProof
import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilyChamberCoordinates
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Langlands.LinearAlgebra.GMFamilyGramVolume
import Langlands.LinearAlgebra.GMFamilyCentralSlice

/-! # Proof of the first variation of the chamber weight

`weightVariation` proves `WeightVariationStatement`. The linear form `Λ` is the inner product
with a point of the relative space at which no simple root of any chamber vanishes. The
boundary identity `chamber_boundary` follows from a Gram covolume computation
(`gramVolume_omit_mul`) and the expansion of that point along the unit rays of a chamber
(`eq_sum_unitRays`). The derivative `first_variation` differentiates the regular line formula
`rayFormula` along `H + s • K` and regroups the chambers above each ray with
`cQM_eq_sum_chambers`. -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

theorem gramVolume_const_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ : Type*} [Fintype κ] [Unique κ] (N : V) (hN : ‖N‖ = 1) :
    gramVolume (fun _ : κ => N) = 1 := by
  simp [gramVolume, Matrix.det_unique, hN]

/-- If a unit vector `N` is orthogonal to all basis vectors but `b i`, removing `b i` divides
the Gram covolume by `|⟪N, b i⟫|`. -/
theorem gramVolume_omit_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (i : ι) (N : V)
    (hN : ‖N‖ = 1)
    (horth : ∀ j, j ≠ i → ⟪N, b j⟫ = 0) :
    gramVolume (fun j : {j // j ≠ i} => b j) * |⟪N, b i⟫| = gramVolume (fun j => b j) := by
  have hcoord : b.coord i N * ⟪N, b i⟫ = 1 := by
    have h1 : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN]; norm_num
    have h2 : ∑ j, b.repr N j * ⟪b j, N⟫ = ⟪N, N⟫ := by
      calc ∑ j, b.repr N j * ⟪b j, N⟫ = ⟪∑ j, b.repr N j • b j, N⟫ := by
            rw [sum_inner]; simp_rw [real_inner_smul_left]
        _ = ⟪N, N⟫ := by rw [b.sum_repr]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [real_inner_comm, horth j hj, mul_zero])
      (by simp)] at h2
    rw [Basis.coord_apply, real_inner_comm, h2, h1]
  let e := Equiv.sumCompl (fun j : ι => j = i)
  have hupd : (Function.update (fun j => b j) i N) ∘ e =
      Sum.elim (fun _ : {j // j = i} => N) (fun j : {j // ¬ j = i} => b j) := by
    ext x
    rcases x with ⟨j, hj⟩ | ⟨j, hj⟩
    · subst hj; simp [e]
    · simp [e, Function.update_of_ne hj]
  have hvol := gramVolume_reindex e (Function.update (fun j => b j) i N)
  rw [hupd, gramVolume_sumElim_of_orthogonal (fun _ : {j // j = i} => N)
      (fun j : {j // ¬ j = i} => b j) (fun _ j => horth j j.2),
    gramVolume_const_unit N hN, one_mul] at hvol
  have hu : gramVolume (Function.update (fun j => b j) i N) =
      |b.coord i N| * gramVolume (fun j => b j) := by
    convert gramVolume_update_basis b i N using 3
  rw [hu] at hvol
  rw [hvol]
  calc |b.coord i N| * gramVolume (fun j => b j) * |⟪N, b i⟫|
      = |b.coord i N * ⟪N, b i⟫| * gramVolume (fun j => b j) := by rw [abs_mul]; ring
    _ = _ := by rw [hcoord, abs_one, one_mul]

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem gramVolume_coe {K : Submodule ℝ E} {ι : Type*} [Fintype ι] (w : ι → K) :
    gramVolume (fun j => (w j : E)) = gramVolume w := rfl

theorem finrank_central_add_relative {R : Finset E} {a : Submodule ℝ E} (ha : IsLeviSpace R a) :
    finrank ℝ (centralSpace R) + finrank ℝ (relativeSpace R a) = finrank ℝ a := by
  have := Submodule.finrank_add_inf_finrank_orthogonal
    (Langlands.GMFamily.centralSpace_le_of_isLeviSpace ha)
  rw [relativeSpace, inf_comm]; exact this

omit [FiniteDimensional ℝ E] in
theorem faceSpace_eq_centralSpace {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Q : Finset E} (hQ : Q ∈ faces R a) :
    faceSpace R a Q = centralSpace (leviRoots R Q) :=
  inf_eq_right.mpr (Langlands.GMFamily.centralSpace_le_of_isLeviSpace
    (isLeviSpace_leviRoots_of_mem_faces hR ha hQ))

theorem finrank_relative_leviRoots {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P Q : Finset E} (hP : P ∈ parabolics R a) (hQ : Q ∈ faces R a)
    (hQP : Q ⊆ P) :
    finrank ℝ (relativeSpace (leviRoots R Q) a) = (faceIndices a P Q).card := by
  have h1 := finrank_faceSpace_add_card hR ha hP hQ hQP
  have h2 := finrank_central_add_relative (isLeviSpace_leviRoots_of_mem_faces hR ha hQ)
  rw [faceSpace_eq_centralSpace hR ha hQ] at h1
  omega

theorem finrank_relative_eq_card {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) :
    finrank ℝ (relativeSpace R a) = Fintype.card (simpleRoots a P) :=
  Module.finrank_eq_card_basis (chamberBasis hR ha hP)

theorem exists_rayFace_erase {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) (i : simpleRoots a P) :
    ∃ Q ∈ rayFaces R a, Q ⊆ P ∧ faceIndices a P Q = Finset.univ.erase i := by
  obtain ⟨Q, hQ, hQP, hJ⟩ := exists_faceIndices hR ha hP (Finset.univ.erase i)
  refine ⟨Q, ?_, hQP, hJ⟩
  simp only [rayFaces, Finset.mem_filter]
  refine ⟨hQ, ?_⟩
  rw [finrank_relative_leviRoots hR ha hP hQ hQP, hJ, finrank_relative_eq_card hR ha hP,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have : 0 < Fintype.card (simpleRoots a P) := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

theorem exists_erase_of_rayFace {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) {Q : Finset E}
    (hQ : Q ∈ rayFaces R a) (hQP : Q ⊆ P) :
    ∃ i, faceIndices a P Q = Finset.univ.erase i := by
  obtain ⟨hQf, hrank⟩ := Finset.mem_filter.mp hQ
  rw [finrank_relative_leviRoots hR ha hP hQf hQP, finrank_relative_eq_card hR ha hP] at hrank
  have hlt : (faceIndices a P Q).card < (Finset.univ : Finset (simpleRoots a P)).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨i, Finset.eq_of_subset_of_card_le (fun j hj => Finset.mem_erase.mpr
    ⟨fun h => hi (h ▸ hj), Finset.mem_univ j⟩) ?_⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega

theorem eq_of_faceIndices_eq {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    {P : Finset E} (hP : P ∈ parabolics R a) {Q Q' : Finset E} (hQ : Q ∈ faces R a)
    (hQ' : Q' ∈ faces R a) (hQP : Q ⊆ P) (hQ'P : Q' ⊆ P)
    (h : faceIndices a P Q = faceIndices a P Q') : Q = Q' :=
  Finset.Subset.antisymm ((faceIndices_subset_iff hR hP hQ' hQ hQ'P hQP).mp h.symm.subset)
    ((faceIndices_subset_iff hR hP hQ hQ' hQP hQ'P).mp h.subset)

theorem inner_unitRay {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R) {P : Finset E}
    (hP : P ∈ parabolics R a) {Q : Finset E} {i : simpleRoots a P} (hQP : Q ⊆ P)
    (hJ : faceIndices a P Q = Finset.univ.erase i) {x : E} (hxa : x ∈ a)
    (hpos : posSet R x = Q) :
    (∀ j, j ≠ i → ⟪((j : a) : E), x⟫ = 0) ∧ 0 < ⟪((i : a) : E), x⟫ := by
  have hsub : posSet R ((⟨x, hxa⟩ : a) : E) ⊆ P := by
    show posSet R x ⊆ P
    rw [hpos]; exact hQP
  have hmem := mem_faceIndices_posSet hR hP ⟨x, hxa⟩ hsub
  simp only [hpos, hJ] at hmem
  refine ⟨fun j hj => (hmem j).mp (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩), ?_⟩
  have h0 := inner_nonneg_simpleRoots hR hP ⟨x, hxa⟩ hsub i
  have hne : ¬ inner ℝ (i : a) (⟨x, hxa⟩ : a) = 0 := fun h => by
    simpa using (hmem i).mpr h
  exact lt_of_le_of_ne h0 (Ne.symm hne)

theorem simpleRoot_mem_relative {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) (j : simpleRoots a P) :
    ((j : a) : E) ∈ relativeSpace R a := by
  have hj : ((j : a) : E) ∈ Submodule.span ℝ (Set.range fun i : simpleRoots a P => ((i : a) : E)) :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [span_simpleRoots_eq hR ha hP] at hj
  exact hj

theorem simpleRoot_ne_zero {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) (j : simpleRoots a P) :
    ((j : a) : E) ≠ 0 := by
  have h := (simpleRoots_independent hR ha hP).ne_zero j
  simpa using h

theorem linearIndependent_simpleRoots_coe {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) :
    LinearIndependent ℝ (fun i : simpleRoots a P => ((i : a) : E)) :=
  (simpleRoots_independent hR ha hP).map' a.subtype (Submodule.ker_subtype a)

theorem eq_sum_unitRays {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) {p : E}
    (hp : p ∈ relativeSpace R a) (M : simpleRoots a P → E) (hM : ∀ i, M i ∈ relativeSpace R a)
    (horth : ∀ i j : simpleRoots a P, j ≠ i → ⟪((j : a) : E), M i⟫ = 0)
    (hdiag : ∀ i : simpleRoots a P, ⟪((i : a) : E), M i⟫ ≠ 0) :
    p = ∑ i : simpleRoots a P, (⟪((i : a) : E), p⟫ / ⟪((i : a) : E), M i⟫) • M i := by
  set d := p - ∑ i : simpleRoots a P, (⟪((i : a) : E), p⟫ / ⟪((i : a) : E), M i⟫) • M i with hd
  have hdV : d ∈ relativeSpace R a :=
    Submodule.sub_mem _ hp (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hM i))
  have horth_d : ∀ j : simpleRoots a P, ⟪((j : a) : E), d⟫ = 0 := by
    intro j
    rw [hd, inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, div_mul_cancel₀ _ (hdiag j), sub_self]
    · intro i _ hij; rw [real_inner_smul_right, horth i j (Ne.symm hij), mul_zero]
    · simp
  have hdspan : d ∈ Submodule.span ℝ (Set.range fun i : simpleRoots a P => ((i : a) : E)) := by
    rw [span_simpleRoots_eq hR ha hP]; exact hdV
  have hker : Submodule.span ℝ (Set.range fun i : simpleRoots a P => ((i : a) : E)) ≤
      LinearMap.ker (innerₛₗ ℝ d) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show innerₛₗ ℝ d _ = 0
    rw [innerₛₗ_apply_apply, real_inner_comm]; exact horth_d j
  have h0 : innerₛₗ ℝ d d = 0 := LinearMap.mem_ker.mp (hker hdspan)
  rw [innerₛₗ_apply_apply] at h0
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem exists_regular_point {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) :
    ∃ p ∈ relativeSpace R a, ∀ P ∈ parabolics R a, ∀ j : simpleRoots a P,
      ⟪((j : a) : E), p⟫ ≠ 0 := by
  obtain ⟨p, hpV, hreg⟩ := Langlands.GMFamily.exists_isRegular
    ((parabolics R a).biUnion fun P => (simpleRoots a P).image fun v : a => (v : E))
    (relativeSpace R a)
  refine ⟨p, hpV, fun P hP j => hreg _ ?_ ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image.mpr ⟨(j : a), j.2, rfl⟩⟩
  · intro h0
    rw [restrictedRoot_eq_zero_iff_forall_inner] at h0
    exact simpleRoot_ne_zero hR ha hP j
      (inner_self_eq_zero.mp (h0 _ (simpleRoot_mem_relative hR ha hP j)))

theorem thetaOf_ne_zero_of_injective {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) {Λ : StrongDual ℝ a}
    (hΛ : ∀ j : simpleRoots a P, Λ (j : a) ≠ 0) {ι : Type*} [Fintype ι]
    (f : ι → simpleRoots a P) (hf : Function.Injective f) :
    thetaOf a (fun x => ((f x : simpleRoots a P) : a)) Λ ≠ 0 := by
  have hpos : 0 < gramVolume (fun x => (((f x : simpleRoots a P) : a) : E)) :=
    (gramVolume_pos_iff _).mpr ((linearIndependent_simpleRoots_coe hR ha hP).comp f hf)
  simp only [thetaOf]
  refine mul_ne_zero (inv_ne_zero (by exact_mod_cast hpos.ne')) (Finset.prod_ne_zero_iff.mpr
    fun x _ => mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hΛ (f x)))

theorem mem_weightRegular_of_ne {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Λ : StrongDual ℝ a}
    (hΛ : ∀ P ∈ parabolics R a, ∀ j : simpleRoots a P, Λ (j : a) ≠ 0) :
    Λ ∈ weightRegular R a := fun P hP =>
  thetaOf_ne_zero_of_injective hR ha hP (hΛ P hP) id Function.injective_id

theorem mem_weightRegular_leviRoots {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Λ : StrongDual ℝ a}
    (hΛ : ∀ P ∈ parabolics R a, ∀ j : simpleRoots a P, Λ (j : a) ≠ 0) {Q : Finset E}
    (hQ : Q ∈ faces R a) : Λ ∈ weightRegular (leviRoots R Q) a := by
  intro S hS
  have hP := union_mem_parabolics hR hQ hS
  have h := theta_inter_leviRoots hR hP hQ Finset.subset_union_left Λ
  rw [union_inter_leviRoots_left hS] at h
  rw [h]
  exact thetaOf_ne_zero_of_injective hR ha hP (hΛ _ hP) Subtype.val Subtype.val_injective

omit [FiniteDimensional ℝ E] in
theorem inv_thetaOf_erase {a : Submodule ℝ E} {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → a)
    (Λ : StrongDual ℝ a) (hΛ : ∀ j, Λ (v j) ≠ 0) (i : ι) (J : Finset ι)
    (hJ : J = Finset.univ.erase i) :
    (thetaOf a (fun j : J => v j) Λ)⁻¹ =
      (gramVolume (fun j : {j // j ≠ i} => (v j : E)) : ℂ) *
        (∏ j, (Complex.I * (Λ (v j) : ℂ))⁻¹) * (Complex.I * (Λ (v i) : ℂ)) := by
  subst hJ
  rw [thetaOf_inv]
  have hg : gramVolume (fun j : (Finset.univ.erase i : Finset ι) => (v j : E)) =
      gramVolume (fun j : {j // j ≠ i} => (v j : E)) :=
    (gramVolume_reindex (Equiv.subtypeEquivRight (fun j => by simp) :
      {j // j ≠ i} ≃ (Finset.univ.erase i : Finset ι))
      (fun j : (Finset.univ.erase i : Finset ι) => (v j : E))).symm
  have hI : Complex.I * (Λ (v i) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hΛ i)
  have hprod : ∏ j : (Finset.univ.erase i : Finset ι), (Complex.I * (Λ (v j) : ℂ))⁻¹ =
      (∏ j, (Complex.I * (Λ (v j) : ℂ))⁻¹) * (Complex.I * (Λ (v i) : ℂ)) := by
    rw [Finset.prod_coe_sort (Finset.univ.erase i) (fun j => (Complex.I * (Λ (v j) : ℂ))⁻¹),
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), mul_assoc,
      inv_mul_cancel₀ hI, mul_one]
  rw [hg, hprod, mul_assoc]

theorem gramVolume_erase_mul {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {P : Finset E} (hP : P ∈ parabolics R a) (i : simpleRoots a P)
    {x : E} (hxV : x ∈ relativeSpace R a) (hx : ‖x‖ = 1)
    (horth : ∀ j, j ≠ i → ⟪((j : a) : E), x⟫ = 0) (hpos : 0 < ⟪((i : a) : E), x⟫) :
    gramVolume (fun j : {j // j ≠ i} => (((j : simpleRoots a P) : a) : E)) *
        ⟪((i : a) : E), x⟫ = gramVolume (fun j : simpleRoots a P => ((j : a) : E)) := by
  have h := gramVolume_omit_mul (chamberBasis hR ha hP) i ⟨x, hxV⟩ hx (fun j hj => by
    show ⟪x, ((chamberBasis hR ha hP j : relativeSpace R a) : E)⟫ = 0
    rw [chamberBasis_apply, real_inner_comm]; exact horth j hj)
  have e3 : |⟪(⟨x, hxV⟩ : relativeSpace R a), chamberBasis hR ha hP i⟫| = ⟪((i : a) : E), x⟫ := by
    show |⟪x, ((chamberBasis hR ha hP i : relativeSpace R a) : E)⟫| = _
    rw [chamberBasis_apply, real_inner_comm, abs_of_pos hpos]
  rw [← gramVolume_coe, ← gramVolume_coe, e3] at h
  simp only [chamberBasis_apply] at h
  convert h using 2

/-- The boundary identity of `ChamberBoundaryStatement` for the inner product with a point `p`
of the relative space at which no simple root vanishes. -/
theorem chamber_boundary {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {p : E} (hp : p ∈ relativeSpace R a)
    {Λ : StrongDual ℝ a} (hΛp : ∀ y : a, Λ y = ⟪p, (y : E)⟫)
    (hΛ : ∀ P ∈ parabolics R a, ∀ j : simpleRoots a P, Λ (j : a) ≠ 0)
    {N : Finset E → E} (hN : UnitRays R a N) {P : Finset E} (hP : P ∈ parabolics R a) (y : a) :
    Complex.I * (Λ y : ℂ) * (theta a P Λ)⁻¹ =
      ∑ Q ∈ rayFaces R a with Q ⊆ P,
        (⟪N Q, (y : E)⟫ : ℂ) * (theta a (P ∩ leviRoots R Q) Λ)⁻¹ := by
  choose Q hQ hQP hJ using exists_rayFace_erase hR ha hP
  have hQf : ∀ i, Q i ∈ faces R a := fun i => (Finset.mem_filter.mp (hQ i)).1
  have hsum : ∑ Q' ∈ rayFaces R a with Q' ⊆ P,
        (⟪N Q', (y : E)⟫ : ℂ) * (theta a (P ∩ leviRoots R Q') Λ)⁻¹ =
      ∑ i, (⟪N (Q i), (y : E)⟫ : ℂ) * (theta a (P ∩ leviRoots R (Q i)) Λ)⁻¹ := by
    symm
    refine Finset.sum_bij (fun i _ => Q i) (fun i _ => Finset.mem_filter.mpr ⟨hQ i, hQP i⟩)
      ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ hij
      by_contra hne
      have hj : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [← hJ i, show Q i = Q j from hij, hJ j] at hj
      simp at hj
    · intro Q' hQ'
      obtain ⟨hQ'r, hQ'P⟩ := Finset.mem_filter.mp hQ'
      obtain ⟨i, hi⟩ := exists_erase_of_rayFace hR ha hP hQ'r hQ'P
      exact ⟨i, Finset.mem_univ _, eq_of_faceIndices_eq hR hP (hQf i)
        (Finset.mem_filter.mp hQ'r).1 (hQP i) hQ'P ((hJ i).trans hi.symm)⟩
  have hinner : ∀ i : simpleRoots a P, (∀ j : simpleRoots a P, j ≠ i →
      ⟪((j : a) : E), N (Q i)⟫ = 0) ∧
      0 < ⟪((i : a) : E), N (Q i)⟫ := fun i =>
    inner_unitRay hR hP (hQP i) (hJ i) (Submodule.mem_inf.mp (hN _ (hQ i)).1).1
      (hN _ (hQ i)).2.2
  have hterm : ∀ i : simpleRoots a P, (⟪N (Q i), (y : E)⟫ : ℂ) * (theta a (P ∩ leviRoots R (Q i)) Λ)⁻¹ =
      Complex.I * (gramVolume (fun j : simpleRoots a P => ((j : a) : E)) : ℂ) *
        (∏ j : simpleRoots a P, (Complex.I * (Λ (j : a) : ℂ))⁻¹) *
        (((⟪((i : a) : E), p⟫ / ⟪((i : a) : E), N (Q i)⟫) * ⟪N (Q i), (y : E)⟫ : ℝ) : ℂ) := by
    intro i
    have hg := gramVolume_erase_mul hR ha hP i (hN _ (hQ i)).1 (hN _ (hQ i)).2.1 (hinner i).1
      (hinner i).2
    rw [theta_inter_leviRoots hR hP (hQf i) (hQP i) Λ,
      inv_thetaOf_erase (fun j : simpleRoots a P => (j : a)) Λ (hΛ P hP) i _ (hJ i)]
    have hci : ((⟪((i : a) : E), N (Q i)⟫ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hinner i).2.ne'
    have hgi : (gramVolume (fun j : {j // j ≠ i} => (((j : simpleRoots a P) : a) : E)) : ℂ) =
        (gramVolume (fun j : simpleRoots a P => ((j : a) : E)) : ℂ) /
          ((⟪((i : a) : E), N (Q i)⟫ : ℝ) : ℂ) := by
      rw [eq_div_iff hci]; exact_mod_cast hg
    rw [hgi, hΛp (i : a), real_inner_comm ((i : a) : E) p]
    push_cast
    field_simp
  have hexp := eq_sum_unitRays hR ha hP hp (fun i => N (Q i)) (fun i => (hN _ (hQ i)).1)
    (fun i j hj => (hinner i).1 j hj) (fun i => (hinner i).2.ne')
  have hΛy : Λ y = ∑ i : simpleRoots a P,
      (⟪((i : a) : E), p⟫ / ⟪((i : a) : E), N (Q i)⟫) * ⟪N (Q i), (y : E)⟫ := by
    rw [hΛp y]
    conv_lhs => rw [hexp]
    rw [sum_inner]; simp_rw [real_inner_smul_left]
  rw [hsum, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, ← Complex.ofReal_sum,
    ← hΛy]
  simp only [theta]
  rw [thetaOf_inv]
  ring

theorem exists_form {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) :
    ∃ p ∈ relativeSpace R a, ∃ Λ : StrongDual ℝ a, (∀ y : a, Λ y = ⟪p, (y : E)⟫) ∧
      ∀ P ∈ parabolics R a, ∀ j : simpleRoots a P, Λ (j : a) ≠ 0 := by
  obtain ⟨p, hp, hpj⟩ := exists_regular_point hR ha
  refine ⟨p, hp, innerSL ℝ (⟨p, (Submodule.mem_inf.mp hp).1⟩ : a), fun y => ?_, ?_⟩
  · rw [innerSL_apply_apply]; rfl
  · intro P hP j
    rw [innerSL_apply_apply]
    show ⟪p, ((j : a) : E)⟫ ≠ 0
    rw [real_inner_comm]; exact hpj P hP j

omit [FiniteDimensional ℝ E] in
theorem posSet_smul_of_pos {R : Finset E} {c : ℝ} (hc : 0 < c) (x : E) :
    posSet R (c • x) = posSet R x := by
  unfold posSet
  refine Finset.filter_congr fun α _ => ?_
  rw [real_inner_smul_right]
  exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩

theorem exists_unitRays {R : Finset E} {a : Submodule ℝ E} (ha : IsLeviSpace R a) :
    ∃ N, UnitRays R a N := by
  have key : ∀ Q ∈ rayFaces R a, ∃ x : E,
      x ∈ relativeSpace R a ∧ ‖x‖ = 1 ∧ posSet R x = Q := by
    intro Q hQ
    obtain ⟨hQf, hrank⟩ := Finset.mem_filter.mp hQ
    obtain ⟨-, q, hqa, rfl⟩ := Finset.mem_filter.mp hQf
    have hC : (centralSpace R).starProjection q ∈ centralSpace R :=
      (centralSpace R).starProjection_apply_mem q
    have hq'a : q - (centralSpace R).starProjection q ∈ a :=
      a.sub_mem hqa (Langlands.GMFamily.centralSpace_le_of_isLeviSpace ha hC)
    have hq'C : q - (centralSpace R).starProjection q ∈ (centralSpace R)ᗮ :=
      (centralSpace R).sub_starProjection_mem_orthogonal q
    have hpos : posSet R (q - (centralSpace R).starProjection q) = posSet R q := by
      unfold posSet
      refine Finset.filter_congr fun α hα => ?_
      rw [inner_sub_right, (Langlands.GMFamily.mem_centralSpace_iff.mp hC) α hα, sub_zero]
    have hq'0 : q - (centralSpace R).starProjection q ≠ 0 := by
      intro h0
      have hempty : posSet R q = ∅ := by
        rw [← hpos, h0]; simp [posSet]
      rw [hempty] at hrank
      have hR' : leviRoots R ∅ = R := by simp [leviRoots]
      rw [hR'] at hrank; omega
    refine ⟨‖q - (centralSpace R).starProjection q‖⁻¹ • (q - (centralSpace R).starProjection q),
      Submodule.smul_mem _ _ (Submodule.mem_inf.mpr ⟨hq'a, hq'C⟩), ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq'0)]
    · rw [posSet_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq'0)), hpos]
  choose! N hN using key
  exact ⟨N, hN⟩

theorem isOrthogonalHeights_of_signedHeight {R : Finset E} {a : Submodule ℝ E}
    {H : Finset E → a} (hH : SignedHeight R a H) : IsOrthogonalHeights R a H := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hH
  intro S hS S' hS' v hadj
  obtain ⟨r, -, hr⟩ := hU S hS S' hS' v hadj
  obtain ⟨r', -, hr'⟩ := hV S hS S' hS' v hadj
  refine ⟨r' - r, ?_⟩
  simp only [Pi.sub_apply, Pi.neg_apply] at hr hr' ⊢
  rw [sub_smul, ← hr, ← hr']; abel

theorem isOrthogonalHeights_add_smul {R : Finset E} {a : Submodule ℝ E} {H K : Finset E → a}
    (hH : IsOrthogonalHeights R a H) (hK : IsOrthogonalHeights R a K) (s : ℝ) :
    IsOrthogonalHeights R a (H + s • K) := by
  intro S hS S' hS' v hadj
  obtain ⟨r, hr⟩ := hH S hS S' hS' v hadj
  obtain ⟨r', hr'⟩ := hK S hS S' hS' v hadj
  refine ⟨r + s * r', ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [add_smul, mul_smul, ← hr, ← hr', smul_sub]; abel

theorem onFace_eq_sum {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Λ : StrongDual ℝ a}
    (hΛ : ∀ P ∈ parabolics R a, ∀ j : simpleRoots a P, Λ (j : a) ≠ 0)
    {G : Finset E → a} (hG : IsOrthogonalHeights R a G) {Q : Finset E} (hQ : Q ∈ faces R a) :
    onFace R a G Q = ((finrank ℝ (relativeSpace (leviRoots R Q) a)).factorial : ℂ)⁻¹ *
      ∑ P ∈ parabolics R a with Q ⊆ P,
        (-(Complex.I * (Λ (G P) : ℂ))) ^ finrank ℝ (relativeSpace (leviRoots R Q) a) *
          (theta a (P ∩ leviRoots R Q) Λ)⁻¹ := by
  have hfam : IsFamily (leviRoots R Q) a (heightFamily a (fun S => G (Q ∪ S))) :=
    isFamily_union hR hQ (isFamily_heightFamily_of_orthogonalHeights R a hG)
  rw [onFace, ((rayFormula E (leviRoots R Q) a (isRootSet_leviRoots hR hQ)
    (isLeviSpace_leviRoots_of_mem_faces hR ha hQ)).2 _ hfam).2 Λ
    (mem_weightRegular_leviRoots hR ha hΛ hQ) 0 _ (fun _ _ => (zero_add _).symm), ray]
  congr 1
  exact cQM_eq_sum_chambers hR hQ (fun P Λ' => (-(Complex.I * (Λ' (G P) : ℂ))) ^
    finrank ℝ (relativeSpace (leviRoots R Q) a)) Λ

/-- The derivative of `FirstVariationStatement`. -/
theorem first_variation {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {H K : Finset E → a} (hH : SignedHeight R a H)
    (hK : SignedHeight R a K) {N : Finset E → E} (hN : UnitRays R a N) {k : Finset E → E}
    (hk : ∀ Q ∈ rayFaces R a, ∀ P ∈ parabolics R a, Q ⊆ P →
      k Q = (faceSpace R a Q).starProjection (K P : E)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => twistedWeight R a (H + s • K))
      (-(∑ Q ∈ rayFaces R a, (⟪N Q, k Q⟫ : ℂ) * onFace R a (H + t • K) Q)) t := by
  obtain ⟨p, hp, Λ, hΛp, hΛ⟩ := exists_form hR ha
  have hHo := isOrthogonalHeights_of_signedHeight hH
  have hKo := isOrthogonalHeights_of_signedHeight hK
  have hreg := mem_weightRegular_of_ne hR ha hΛ
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ (relativeSpace R a) = n := ⟨_, rfl⟩
  have hval : ∀ s : ℝ, twistedWeight R a (H + s • K) =
      (n.factorial : ℂ)⁻¹ * ∑ P ∈ parabolics R a,
        (-(Complex.I * (((Λ (H P) + s * Λ (K P) : ℝ)) : ℂ))) ^ n * (theta a P Λ)⁻¹ := by
    intro s
    rw [((rayFormula E R a hR ha).2 _ (isFamily_heightFamily_of_orthogonalHeights R a
      (isOrthogonalHeights_add_smul hHo hKo s))).2 Λ hreg 0 _ (fun _ _ => (zero_add _).symm)]
    simp only [ray, hn, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
  have hderiv : HasDerivAt (fun s : ℝ => (n.factorial : ℂ)⁻¹ * ∑ P ∈ parabolics R a,
        (-(Complex.I * (((Λ (H P) + s * Λ (K P) : ℝ)) : ℂ))) ^ n * (theta a P Λ)⁻¹)
      ((n.factorial : ℂ)⁻¹ * ∑ P ∈ parabolics R a,
        ((n : ℂ) * (-(Complex.I * (((Λ (H P) + t * Λ (K P) : ℝ)) : ℂ))) ^ (n - 1) *
          (-(Complex.I * ((Λ (K P) : ℝ) : ℂ)))) * (theta a P Λ)⁻¹) t := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun P _ => ?_)
    refine HasDerivAt.mul_const ?_ _
    refine HasDerivAt.fun_pow ?_ n
    refine HasDerivAt.neg (HasDerivAt.const_mul _ ?_)
    have h1 : HasDerivAt (fun s : ℝ => Λ (H P) + s * Λ (K P)) (Λ (K P)) t := by
      simpa using ((hasDerivAt_id t).mul_const (Λ (K P))).const_add (Λ (H P))
    exact h1.ofReal_comp
  rw [show (fun s : ℝ => twistedWeight R a (H + s • K)) = _ from funext hval]
  refine hderiv.congr_deriv ?_
  rcases n with _ | m
  · have hempty : rayFaces R a = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun Q hQ => ?_
      have := (Finset.mem_filter.mp hQ).2
      omega
    simp [hempty]
  · have hrank : ∀ Q ∈ rayFaces R a, finrank ℝ (relativeSpace (leviRoots R Q) a) = m := by
      intro Q hQ
      have := (Finset.mem_filter.mp hQ).2
      omega
    have hface : ∀ Q ∈ rayFaces R a, onFace R a (H + t • K) Q = (m.factorial : ℂ)⁻¹ *
        ∑ P ∈ parabolics R a with Q ⊆ P,
          (-(Complex.I * (((Λ (H P) + t * Λ (K P) : ℝ)) : ℂ))) ^ m *
            (theta a (P ∩ leviRoots R Q) Λ)⁻¹ := by
      intro Q hQ
      rw [onFace_eq_sum hR ha hΛ (isOrthogonalHeights_add_smul hHo hKo t)
        (Finset.mem_filter.mp hQ).1, hrank Q hQ]
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
    have hinnerk : ∀ Q ∈ rayFaces R a, ∀ P ∈ parabolics R a, Q ⊆ P →
        ⟪N Q, (K P : E)⟫ = ⟪N Q, k Q⟫ := by
      intro Q hQ P hP hQP
      have hmem : N Q ∈ faceSpace R a Q := by
        have h := (mem_faceSpace_posSet hR a (q := N Q) (x := N Q)).2
          ⟨(Submodule.mem_inf.mp (hN Q hQ).1).1, fun r _ h => h⟩
        rwa [(hN Q hQ).2.2] at h
      rw [hk Q hQ P hP hQP, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hmem]
    have key : ∀ g : Finset E → ℂ,
        ∑ Q ∈ rayFaces R a, (⟪N Q, k Q⟫ : ℂ) * ((m.factorial : ℂ)⁻¹ *
          ∑ P ∈ parabolics R a with Q ⊆ P, g P ^ m * (theta a (P ∩ leviRoots R Q) Λ)⁻¹) =
        ∑ P ∈ parabolics R a, (m.factorial : ℂ)⁻¹ * g P ^ m *
          (Complex.I * (Λ (K P) : ℂ) * (theta a P Λ)⁻¹) := by
      intro g
      calc _ = ∑ Q ∈ rayFaces R a, ∑ P ∈ parabolics R a with Q ⊆ P,
              (m.factorial : ℂ)⁻¹ * g P ^ m *
                ((⟪N Q, (K P : E)⟫ : ℂ) * (theta a (P ∩ leviRoots R Q) Λ)⁻¹) := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun P hP => ?_
            obtain ⟨hP', hQP⟩ := Finset.mem_filter.mp hP
            rw [hinnerk Q hQ P hP' hQP]; ring
        _ = ∑ P ∈ parabolics R a, ∑ Q ∈ rayFaces R a with Q ⊆ P,
              (m.factorial : ℂ)⁻¹ * g P ^ m *
                ((⟪N Q, (K P : E)⟫ : ℂ) * (theta a (P ∩ leviRoots R Q) Λ)⁻¹) := by
            refine Finset.sum_comm' fun Q P => ?_
            simp only [Finset.mem_filter]; tauto
        _ = _ := by
            refine Finset.sum_congr rfl fun P hP => ?_
            rw [← Finset.mul_sum, chamber_boundary hR ha hp hΛp hΛ hN hP (K P)]
    have hL : ∑ Q ∈ rayFaces R a, (⟪N Q, k Q⟫ : ℂ) * onFace R a (H + t • K) Q =
        ∑ Q ∈ rayFaces R a, (⟪N Q, k Q⟫ : ℂ) * ((m.factorial : ℂ)⁻¹ *
          ∑ P ∈ parabolics R a with Q ⊆ P,
            (-(Complex.I * (((Λ (H P) + t * Λ (K P) : ℝ)) : ℂ))) ^ m *
              (theta a (P ∩ leviRoots R Q) Λ)⁻¹) :=
      Finset.sum_congr rfl fun Q hQ => by rw [hface Q hQ]
    rw [hL, key, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have h2 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp

/-- The first variation of the chamber weight along signed heights (MW II.1.5). -/
theorem weightVariation : WeightVariationStatement.{u} := by
  refine ⟨fun E _ _ _ R a hR ha => ?_, fun E _ _ _ R a hR ha H K hH hK N hN k hk t =>
    first_variation hR ha hH hK hN hk t⟩
  obtain ⟨p, hp, Λ, hΛp, hΛ⟩ := exists_form hR ha
  exact ⟨exists_unitRays ha, Λ, mem_weightRegular_of_ne hR ha hΛ,
    fun Q hQ => mem_weightRegular_leviRoots hR ha hΛ (Finset.mem_filter.mp hQ).1,
    fun N hN P hP y => chamber_boundary hR ha hp hΛp hΛ hN hP y⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
