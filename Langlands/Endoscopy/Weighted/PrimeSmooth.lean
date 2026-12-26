import Langlands.Endoscopy.Weighted.PrimeCoefficients
import Langlands.LinearAlgebra.GMFamilySmoothDivision
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple

/-! # Smoothness of Arthur's functions `d'_Q` (Arthur 1981, Lemma 6.1) -/

noncomputable section

open scoped RealInnerProductSpace ContDiff Topology
open Classical Set

namespace Langlands.Endoscopy.Weighted

open Langlands.NormalizedIntertwining (isOpen_dense_inter)

open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {R : Finset E} {a : Submodule ℝ E} {P Q : Finset E}

section Aux

theorem restrictParam_self' (μ : StrongDual ℝ a) : restrictParam a a μ = μ := by
  ext v
  rw [restrictParam_apply_inclusion le_rfl]
  rfl

theorem restrictParam_extendParam {b : Submodule ℝ E} (hba : b ≤ a) (μ : StrongDual ℝ b) :
    restrictParam a b (extendParam b a μ) = μ := by
  ext v
  rw [restrictParam_apply_inclusion hba]
  change μ (b.orthogonalProjectionOnto ((Submodule.inclusion hba v : a) : E)) = μ v
  rw [show ((Submodule.inclusion hba v : a) : E) = (v : E) from rfl,
    b.orthogonalProjectionOnto_mem_subspace_eq_self v]

theorem contDiff_restrictParam (b : Submodule ℝ E) :
    ContDiff ℝ ∞ (restrictParam a b) :=
  contDiff_extendParam a b

theorem continuous_paramProj (b : Submodule ℝ E) : Continuous (paramProj a b) :=
  ((ContinuousLinearMap.compL ℝ a a ℝ).flip
    (a.orthogonalProjectionOnto.comp (b.starProjection.comp a.subtypeL))).continuous

/-- Off finitely many nonzero vectors, a parameter vanishes on none of them: an open dense
condition. -/
theorem isOpen_dense_offFinset {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Finset V) (h0 : (0 : V) ∉ s) :
    IsOpen {Λ : StrongDual ℝ V | ∀ e ∈ s, Λ e ≠ 0} ∧
      Dense {Λ : StrongDual ℝ V | ∀ e ∈ s, Λ e ≠ 0} := by
  constructor
  · have : {Λ : StrongDual ℝ V | ∀ e ∈ s, Λ e ≠ 0} = ⋂ e ∈ s, {Λ | Λ e ≠ 0} := by
      ext Λ
      simp
    rw [this]
    exact isOpen_biInter_finset fun e _ =>
      isOpen_ne_fun (ContinuousLinearMap.apply ℝ ℝ e).continuous continuous_const
  · let l (e : V) : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
    have hn : ∀ e ∈ s, l e ≠ 0 := by
      intro e he hz
      have h1 : l e (innerSL ℝ e) = 0 := by rw [hz]; rfl
      change innerSL ℝ e e = 0 at h1
      rw [innerSL_apply_apply, inner_self_eq_zero] at h1
      exact h0 (h1 ▸ he)
    exact dense_nonzero_forms (V := StrongDual ℝ V) s l hn

/-- Two distinct simple roots of a chamber are separated by a parameter. -/
theorem exists_separating_param (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) {i j : simpleRoots a P} (hij : i ≠ j) :
    ∃ Λ : StrongDual ℝ a, Λ (i : a) = 0 ∧ Λ (j : a) ≠ 0 := by
  let v : simpleRoots a P → a := fun k => (k : a)
  have hv : LinearIndependent ℝ v := simpleRoots_independent hR ha hP
  refine ⟨innerSL ℝ (gramDual v j), ?_, ?_⟩
  · rw [innerSL_apply_apply]
    exact inner_gramDual_ne v hv (Ne.symm hij)
  · rw [innerSL_apply_apply, inner_gramDual_self v hv j]
    exact one_ne_zero

omit [FiniteDimensional ℝ E] in
theorem gramVolume_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (v : ι → E) :
    gramVolume v = 1 := by
  unfold gramVolume
  rw [show Matrix.det (Matrix.of fun i j => ⟪v i, v j⟫) = 1 by
    convert Matrix.det_isEmpty
    infer_instance]
  exact Real.sqrt_one

theorem contDiff_chamberCoeff (K : Finset (simpleRoots a P)) :
    ContDiff ℝ ∞ (chamberCoeff (a := a) P K) := by
  have h (v : a) : ContDiff ℝ ∞ fun Λ : StrongDual ℝ a => Complex.I * ((Λ v : ℝ) : ℂ) := by
    have h₁ : ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => Λ v) := contDiff_id.clm_apply contDiff_const
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₁)
  unfold chamberCoeff
  exact contDiff_const.mul (contDiff_prod fun i _ => h (i : a))

/-- `d'_Q` of the family constant on chambers is continuous on its regular set. -/
theorem continuousOn_dPrime_const (hR : IsRootSet R) {φ : StrongDual ℝ a → ℂ}
    (hφ : Continuous φ) (Q : Finset E) :
    ContinuousOn (dPrime R a (fun _ => φ) Q) (primeRegular R a Q) := by
  have hrest (b : Submodule ℝ E) : Continuous (restrictParam a b) :=
    (contDiff_restrictParam b).continuous
  unfold dPrime
  refine continuousOn_finsetSum _ fun Q' hQ' => ?_
  have hf := (Finset.mem_filter.mp hQ').1
  have h1 : Continuous fun Λ => famRestrict R a (fun _ => φ) Q' Λ := by
    simp only [famRestrict_const hR φ hf]
    exact hφ.comp (continuous_paramProj _)
  have h2 : Continuous fun Λ : StrongDual ℝ a =>
      thetaHat (Q ∩ leviRoots R Q') (restrictParam a (faceSpace R a Q) Λ) := by
    simp only [thetaHat_eq_thetaOf_gramDual]
    exact continuous_thetaOf_restrictParam _
  have h3 : Continuous fun Λ : StrongDual ℝ a =>
      theta (faceSpace R a Q') Q' (restrictParam a (faceSpace R a Q') Λ) :=
    continuous_thetaOf_restrictParam _
  refine (((continuousOn_const.mul h1.continuousOn).mul
    (h2.continuousOn.inv₀ fun Λ hΛ => (hΛ Q' hQ').1)).mul
    (h3.continuousOn.inv₀ fun Λ hΛ => (hΛ Q' hQ').2))

theorem isOpen_dense_biInter {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → Set X) (h : ∀ i ∈ s, IsOpen (f i) ∧ Dense (f i)) :
    IsOpen (⋂ i ∈ s, f i) ∧ Dense (⋂ i ∈ s, f i) :=
  ⟨isOpen_biInter_finset fun i hi => (h i hi).1,
    dense_biInter_finset_of_isOpen s f (fun i hi => (h i hi).1) (fun i hi => (h i hi).2)⟩

/-- The rank of a face in its own space: the simple roots of `P` split into those of the face
`Q` (projected to `𝔞_Q`) and those vanishing on `𝔞_Q`. -/
theorem card_simpleRoots_face (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ faces R a) (hQP : Q ⊆ P) :
    (simpleRoots (faceSpace R a Q) Q).card + (faceIndices a P Q).card =
      (simpleRoots a P).card := by
  have h1 := finrank_faceSpace_add_card hR ha hP hQ hQP
  have h2 := finrank_faceSpace_add_card hR ha hP (empty_mem_faces R a) (Finset.empty_subset P)
  rw [faceIndices_empty hR hP, Finset.card_univ, Fintype.card_coe] at h2
  have hb := isLeviSpace_faceSpace hR ha hQ
  have hQb := mem_parabolics_faceSpace hR hQ
  have h3 := finrank_faceSpace_add_card hR hb hQb (empty_mem_faces R _) (Finset.empty_subset Q)
  rw [faceIndices_empty hR hQb, Finset.card_univ, Fintype.card_coe,
    faceSpace_faceSpace (Finset.empty_subset Q)] at h3
  omega

theorem faceIndices_nonempty (hR : IsRootSet R) (hP : P ∈ parabolics R a) (hQ : Q ∈ faces R a)
    (hQP : Q ⊆ P) (hne : Q ≠ P) : (faceIndices a P Q).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hsub : faceIndices a P Q ⊆ faceIndices a P P := by rw [h]; exact Finset.empty_subset _
  exact hne (Finset.Subset.antisymm hQP ((faceIndices_subset_iff hR hP hQ
    (parabolics_subset_faces R a hP) hQP le_rfl).mp hsub))

/-- A parameter vanishing on the simple root `γ` is extended from the wall of `γ`. -/
theorem extendParam_restrictParam_of_wall (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    {γ : simpleRoots a P} {Q₁ : Finset E} (hQ₁ : Q₁ ∈ faces R a) (hQ₁P : Q₁ ⊆ P)
    (hγ : faceIndices a P Q₁ = {γ}) (Λ : StrongDual ℝ a) (hΛ : Λ (γ : a) = 0) :
    extendParam (faceSpace R a Q₁) a (restrictParam a (faceSpace R a Q₁) Λ) = Λ := by
  have h1 := extendParam_paramProj_restrictParam (le_refl (faceSpace R a Q₁)) Λ
  rw [paramProj_self] at h1
  rw [h1]
  ext v
  rw [paramProj_apply_inclusion (faceSpace_le Q₁)]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    ((ℝ ∙ ((γ : a) : E)).orthogonalProjectionOnto (v : E)).2
  have he : Submodule.inclusion (faceSpace_le Q₁) (restrictedRoot (faceSpace R a Q₁) (v : E)) =
      v - t • (γ : a) := by
    apply Subtype.ext
    change (restrictedRoot (faceSpace R a Q₁) (v : E) : E) = (v : E) - t • ((γ : a) : E)
    rw [coe_restrictedRoot_wall hR hP hQ₁ hQ₁P hγ v.2, ht]
    rfl
  rw [he, map_sub, map_smul, hΛ, smul_zero, sub_zero]

end Aux

set_option maxHeartbeats 1000000 in
/-- **Arthur 1981, Lemma 6.1, chamber case.** For a chamber `P` of a Levi space and a smooth
function `φ`, the function `c'_P` of the family constant on chambers equal to `φ` agrees on its
regular set with a smooth function. The proof is by induction on the number of simple roots. -/
theorem dPrime_smooth_chamber (n : ℕ) :
    ∀ (R : Finset E) (a : Submodule ℝ E) (P : Finset E), IsRootSet R → IsLeviSpace R a →
      P ∈ parabolics R a → (simpleRoots a P).card = n →
      ∀ φ : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ φ →
        ∃ g : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ g ∧
          ∀ Λ ∈ primeRegular R a P, g Λ = dPrime R a (fun _ => φ) P Λ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R a P hR ha hP hn φ hφ
  let F' := (faces R a).filter (fun Q => Q ⊆ P ∧ Q ≠ P)
  have hface : ∀ Q, ∃ g : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ g ∧
      (Q ∈ F' → ∀ Λ ∈ primeRegular R a Q, g Λ = dPrime R a (fun _ => φ) Q Λ) := by
    intro Q
    by_cases hQF : Q ∈ F'
    · obtain ⟨hQ, hQP, hQne⟩ := Finset.mem_filter.mp hQF
      have hb := isLeviSpace_faceSpace hR ha hQ
      have hQb := mem_parabolics_faceSpace hR hQ
      have hcard := card_simpleRoots_face hR ha hP hQ hQP
      have hpos := (faceIndices_nonempty hR hP hQ hQP hQne).card_pos
      have hlt : (simpleRoots (faceSpace R a Q) Q).card < n := by omega
      obtain ⟨g', hg's, hg'⟩ := ih _ hlt R (faceSpace R a Q) Q hR hb hQb rfl
        (φ ∘ extendParam (faceSpace R a Q) a) (hφ.comp (contDiff_extendParam _ a))
      refine ⟨g' ∘ restrictParam a (faceSpace R a Q), hg's.comp (contDiff_restrictParam _),
        fun _ Λ hΛ => ?_⟩
      rw [Function.comp_apply,
        hg' _ ((primeRegular_faceSpace_iff hR (Finset.Subset.refl Q) Λ).mpr hΛ),
        dPrime_faceSpace hR (Finset.Subset.refl Q)]
    · exact ⟨0, contDiff_const, fun h => absurd h hQF⟩
  choose G hGs hG using hface
  let l : simpleRoots a P → StrongDual ℝ a →L[ℝ] ℝ := fun i => ContinuousLinearMap.apply ℝ ℝ (i : a)
  let V : ℝ := gramVolume (fun i : (Finset.univ : Finset (simpleRoots a P)) => ((i.1 : a) : E))
  let N : StrongDual ℝ a → ℂ := fun Λ =>
    (V : ℂ) * (φ Λ - ∑ Q ∈ F', chamberCoeff P (faceIndices a P Q) Λ * G Q Λ)
  have hNs : ContDiff ℝ ∞ N := contDiff_const.mul
    (hφ.sub (ContDiff.sum fun Q _ => (contDiff_chamberCoeff _).mul (hGs Q)))
  have hind : LinearIndependent ℝ (fun i : simpleRoots a P => (i : a)) :=
    simpleRoots_independent hR ha hP
  have hV : V ≠ 0 := by
    refine (gramVolume_ne_zero_iff _).mpr ?_
    exact ((hind.map' a.subtype (Submodule.ker_subtype a)).comp _ Subtype.val_injective)
  have hPF : P ∈ faces R a := parabolics_subset_faces R a hP
  -- the generic identity `N = (∏ iΛ(α)) d'_P`
  obtain ⟨E₀, h0, hE₀⟩ := exists_dPrime_inversion hR ha hP hφ
  have hgen : ∀ Λ : StrongDual ℝ a, (∀ e ∈ E₀, Λ e ≠ 0) → (∀ i : simpleRoots a P, Λ (i : a) ≠ 0) →
      (∀ Q ∈ F', Λ ∈ primeRegular R a Q) →
      N Λ = (∏ i ∈ Finset.univ, imaginaryFactor (l i) Λ) * dPrime R a (fun _ => φ) P Λ := by
    intro Λ hΛ hx hreg
    have hθ : theta a P Λ ≠ 0 := thetaOf_ne_zero _ hind Λ hx
    have hinv := hE₀ Λ hΛ hθ
    rw [Finset.sum_congr rfl (fun Q hQ => by
      rw [theta_mul_inv_theta_inter hR hP (Finset.mem_filter.mp hQ).1
        (Finset.mem_filter.mp hQ).2 Λ hx])] at hinv
    have hsplit : (faces R a).filter (· ⊆ P) = insert P F' := by
      ext Q
      simp only [F', Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hQ, hQP⟩
        by_cases h : Q = P
        · exact Or.inl h
        · exact Or.inr ⟨hQ, hQP, h⟩
      · rintro (h | ⟨hQ, hQP, _⟩)
        · rw [h]
          exact ⟨hPF, Finset.Subset.refl P⟩
        · exact ⟨hQ, hQP⟩
    have hPnot : P ∉ F' := fun h => (Finset.mem_filter.mp h).2.2 rfl
    rw [hsplit, Finset.sum_insert hPnot, faceIndices_self] at hinv
    have hc0 : chamberCoeff P (∅ : Finset (simpleRoots a P)) Λ =
        (V : ℂ)⁻¹ * ∏ i ∈ Finset.univ, imaginaryFactor (l i) Λ := by
      unfold chamberCoeff
      rw [gramVolume_isEmpty, Finset.sdiff_empty, Complex.ofReal_div, Complex.ofReal_one, one_div]
      rfl
    have hsum : ∑ Q ∈ F', chamberCoeff P (faceIndices a P Q) Λ * dPrime R a (fun _ => φ) Q Λ =
        ∑ Q ∈ F', chamberCoeff P (faceIndices a P Q) Λ * G Q Λ :=
      Finset.sum_congr rfl fun Q hQ => by rw [hG Q hQ Λ (hreg Q hQ)]
    rw [hc0, hsum] at hinv
    have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
    change (V : ℂ) * (φ Λ - ∑ Q ∈ F', chamberCoeff P (faceIndices a P Q) Λ * G Q Λ) = _
    rw [hinv]
    field_simp
    ring
  -- vanishing on the walls
  have hwall : ∀ γ : simpleRoots a P, ∀ Λ₀ : StrongDual ℝ a, l γ Λ₀ = 0 → N Λ₀ = 0 := by
    intro γ Λ₀ hΛ₀
    obtain ⟨Q₁, hQ₁, hQ₁P, hγ⟩ := exists_faceIndices hR ha hP {γ}
    have hb := isLeviSpace_faceSpace hR ha hQ₁
    have hQ₁b := mem_parabolics_faceSpace hR hQ₁
    have hγmem : γ ∈ faceIndices a P Q₁ := by rw [hγ]; exact Finset.mem_singleton_self γ
    have hγ0 : restrictedRoot (faceSpace R a Q₁) ((γ : a) : E) = 0 :=
      (face_restrictedRoot_simple_eq_zero_iff hR ha hP hQ₁ hQ₁P γ).mpr hγmem
    have hQ₁ne : Q₁ ≠ P := by
      intro h
      subst h
      rw [faceIndices_self] at hγ
      exact Finset.singleton_ne_empty γ hγ.symm
    let ψ := φ ∘ extendParam (faceSpace R a Q₁) a
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_extendParam _ a)
    obtain ⟨E₁, h01, hE₁⟩ := exists_dPrime_inversion hR hb hQ₁b hψ
    let F₁ := (faces R (faceSpace R a Q₁)).filter (· ⊆ Q₁)
    let W : Finset (faceSpace R a Q₁) := (Finset.univ.filter (· ≠ γ)).image
      (fun i : simpleRoots a P => restrictedRoot (faceSpace R a Q₁) ((i : a) : E))
    have h0W : (0 : faceSpace R a Q₁) ∉ W := by
      intro h
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
      have := (face_restrictedRoot_simple_eq_zero_iff hR ha hP hQ₁ hQ₁P i).mp he
      rw [hγ] at this
      exact (Finset.mem_filter.mp hi).2 (Finset.mem_singleton.mp this)
    have hkey : ∀ μ : StrongDual ℝ (faceSpace R a Q₁), (∀ e ∈ E₁, μ e ≠ 0) →
        (∀ e ∈ W, μ e ≠ 0) → theta (faceSpace R a Q₁) Q₁ μ ≠ 0 →
        (∀ Q ∈ F₁, μ ∈ primeRegular R (faceSpace R a Q₁) Q) →
        N (extendParam (faceSpace R a Q₁) a μ) = 0 := by
      intro μ hμE hμW hθ hμreg
      have hμx : ∀ i : simpleRoots a P, i ≠ γ →
          μ (restrictedRoot (faceSpace R a Q₁) ((i : a) : E)) ≠ 0 := fun i hi =>
        hμW _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      have hinv := hE₁ μ hμE hθ
      have hres : restrictParam a (faceSpace R a Q₁) (extendParam (faceSpace R a Q₁) a μ) = μ :=
        restrictParam_extendParam (faceSpace_le Q₁) μ
      have hterm : ∀ Q ∈ F₁, theta (faceSpace R a Q₁) Q₁ μ *
          (theta (faceSpace R a Q₁) (Q₁ ∩ leviRoots R Q) μ)⁻¹ *
            dPrime R (faceSpace R a Q₁) (fun _ => ψ) Q μ =
          chamberCoeff P (faceIndices a P Q) (extendParam (faceSpace R a Q₁) a μ) *
            G Q (extendParam (faceSpace R a Q₁) a μ) := by
        intro Q hQ
        obtain ⟨hQb, hQQ₁⟩ := Finset.mem_filter.mp hQ
        have hQa : Q ∈ faces R a := (mem_faces_faceSpace_iff hR hQQ₁).mp hQb
        have hQF : Q ∈ F' := Finset.mem_filter.mpr ⟨hQa, hQQ₁.trans hQ₁P,
          fun h => hQ₁ne (Finset.Subset.antisymm hQ₁P (h ▸ hQQ₁))⟩
        rw [theta_wall_mul_inv hR ha hP hQ₁ hQ₁P hγ hQa hQQ₁ μ hμx]
        have hD := dPrime_faceSpace hR hQQ₁ φ (extendParam (faceSpace R a Q₁) a μ)
        rw [hres] at hD
        have hreg : extendParam (faceSpace R a Q₁) a μ ∈ primeRegular R a Q :=
          (primeRegular_faceSpace_iff hR hQQ₁ _).mp (by rw [hres]; exact hμreg Q hQ)
        rw [hD, hG Q hQF _ hreg]
      rw [Finset.sum_congr rfl hterm] at hinv
      have hΛγ : (extendParam (faceSpace R a Q₁) a μ) (γ : a) = 0 := by
        change μ ((faceSpace R a Q₁).orthogonalProjectionOnto ((γ : a) : E)) = 0
        change μ (restrictedRoot (faceSpace R a Q₁) ((γ : a) : E)) = 0
        rw [hγ0, map_zero]
      have hF : ∑ Q ∈ F', chamberCoeff P (faceIndices a P Q) (extendParam (faceSpace R a Q₁) a μ) *
            G Q (extendParam (faceSpace R a Q₁) a μ) =
          ∑ Q ∈ F₁, chamberCoeff P (faceIndices a P Q) (extendParam (faceSpace R a Q₁) a μ) *
            G Q (extendParam (faceSpace R a Q₁) a μ) := by
        rw [← Finset.sum_filter_of_ne (p := fun Q => Q ⊆ Q₁)]
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext Q
          simp only [F', F₁, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hQa, _, _⟩, hQQ₁⟩
            exact ⟨(mem_faces_faceSpace_iff hR hQQ₁).mpr hQa, hQQ₁⟩
          · rintro ⟨hQb, hQQ₁⟩
            exact ⟨⟨(mem_faces_faceSpace_iff hR hQQ₁).mp hQb, hQQ₁.trans hQ₁P,
              fun h => hQ₁ne (Finset.Subset.antisymm hQ₁P (h ▸ hQQ₁))⟩, hQQ₁⟩
        · intro Q hQ hne
          obtain ⟨hQa, hQP, _⟩ := Finset.mem_filter.mp hQ
          by_contra hQQ₁
          apply hne
          have hγK : γ ∉ faceIndices a P Q := fun h => hQQ₁
            ((faceIndices_subset_iff hR hP hQ₁ hQa hQ₁P hQP).mp
              (by rw [hγ]; exact Finset.singleton_subset_iff.mpr h))
          unfold chamberCoeff
          rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ γ, hγK⟩)
            (by rw [hΛγ]; simp)]
          simp
      change (V : ℂ) * (φ (extendParam (faceSpace R a Q₁) a μ) - _) = 0
      rw [hF, ← hinv]
      simp [ψ]
    -- density on the wall
    have hS1 := isOpen_dense_offFinset E₁ h01
    have hS2 := isOpen_dense_offFinset W h0W
    have hS3 := isOpen_dense_theta hR hb (le_refl (faceSpace R a Q₁)) hQ₁b
    simp only [restrictParam_self'] at hS3
    have hS4 := isOpen_dense_biInter F₁ (fun Q => primeRegular R (faceSpace R a Q₁) Q)
      (fun Q hQ => isOpen_dense_primeRegular hR hb (Finset.mem_filter.mp hQ).1)
    have hS := isOpen_dense_inter (isOpen_dense_inter (isOpen_dense_inter hS1 hS2) hS3) hS4
    have hzero : N ∘ extendParam (faceSpace R a Q₁) a = fun _ => 0 := by
      refine Continuous.ext_on hS.2 (hNs.continuous.comp (contDiff_extendParam _ a).continuous)
        continuous_const ?_
      rintro μ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact hkey μ h1 h2 h3 (fun Q hQ => Set.mem_iInter₂.mp h4 Q hQ)
    have hΛ' := extendParam_restrictParam_of_wall hR hP hQ₁ hQ₁P hγ Λ₀ hΛ₀
    rw [← hΛ']
    exact congrFun hzero _
  -- division
  have hn' : ∀ i ∈ (Finset.univ : Finset (simpleRoots a P)), l i ≠ 0 := by
    intro i _ hz
    have h1 : l i (innerSL ℝ (i : a)) = 0 := by rw [hz]; rfl
    change innerSL ℝ (i : a) (i : a) = 0 at h1
    rw [innerSL_apply_apply, inner_self_eq_zero] at h1
    exact hind.ne_zero i h1
  have hsep : ∀ i ∈ (Finset.univ : Finset (simpleRoots a P)), ∀ j ∈ Finset.univ, i ≠ j →
      ∃ x, l i x = 0 ∧ l j x ≠ 0 := fun i _ j _ hij => exists_separating_param hR ha hP hij
  obtain ⟨u, hus, hu⟩ := smooth_factor_hyperplanes Finset.univ l hn' hsep hNs
    (fun i _ Λ h => hwall i Λ h)
  refine ⟨u, hus, ?_⟩
  -- extension from a dense set
  let Ua : Set (StrongDual ℝ a) := ({Λ | ∀ e ∈ E₀, Λ e ≠ 0} ∩
    {Λ | ∀ e ∈ (Finset.univ.image fun i : simpleRoots a P => (i : a)), Λ e ≠ 0}) ∩
      ⋂ Q ∈ F', primeRegular R a Q
  have h0im : (0 : a) ∉ (Finset.univ.image fun i : simpleRoots a P => (i : a)) := by
    intro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    exact hind.ne_zero i he
  have hUa := isOpen_dense_inter (isOpen_dense_inter (isOpen_dense_offFinset E₀ h0)
    (isOpen_dense_offFinset _ h0im))
    (isOpen_dense_biInter F' (fun Q => primeRegular R a Q)
      (fun Q hQ => isOpen_dense_primeRegular hR ha (Finset.mem_filter.mp hQ).1))
  have heq : EqOn u (dPrime R a (fun _ => φ) P) (primeRegular R a P ∩ Ua) := by
    rintro Λ ⟨_, ⟨⟨h1, h2⟩, h3⟩⟩
    have hx : ∀ i : simpleRoots a P, Λ (i : a) ≠ 0 := fun i =>
      h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hX : ∏ i ∈ Finset.univ, imaginaryFactor (l i) Λ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => imaginaryFactor_eq_zero.not.mpr (hx i)
    have h := (hu Λ).symm.trans (hgen Λ h1 hx (fun Q hQ => Set.mem_iInter₂.mp h3 Q hQ))
    exact mul_left_cancel₀ hX h
  have hopen := (isOpen_dense_primeRegular hR ha hPF).1
  intro Λ hΛ
  exact heq.of_subset_closure hus.continuous.continuousOn
    (continuousOn_dPrime_const hR hφ.continuous P) inter_subset_left
    (hUa.2.open_subset_closure_inter hopen) hΛ

/-- **Arthur 1981, Lemma 6.1.** For a face `Q` of a Levi space and a smooth function `φ`, the
function `c'_Q` of the family constant on chambers equal to `φ` agrees on its regular set with a
smooth function. -/
theorem dPrime_smooth (hR : IsRootSet R) (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a)
    {φ : StrongDual ℝ a → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ g : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ g ∧
      ∀ Λ ∈ primeRegular R a Q, g Λ = dPrime R a (fun _ => φ) Q Λ := by
  obtain ⟨g', hg's, hg'⟩ := dPrime_smooth_chamber _ R (faceSpace R a Q) Q hR
    (isLeviSpace_faceSpace hR ha hQ) (mem_parabolics_faceSpace hR hQ) rfl
    (φ ∘ extendParam (faceSpace R a Q) a) (hφ.comp (contDiff_extendParam _ a))
  refine ⟨g' ∘ restrictParam a (faceSpace R a Q), hg's.comp (contDiff_restrictParam _),
    fun Λ hΛ => ?_⟩
  rw [Function.comp_apply,
    hg' _ ((primeRegular_faceSpace_iff hR (Finset.Subset.refl Q) Λ).mpr hΛ),
    dPrime_faceSpace hR (Finset.Subset.refl Q)]

/-- For a family `d`, the function `d'_Q` has a limit at `0` along its regular set. -/
theorem tendsto_dPrime (hR : IsRootSet R) (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a)
    {d : Finset E → StrongDual ℝ a → ℂ} (hd : IsFamily R a d) :
    ∃ g : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ g ∧
      ∀ Λ ∈ primeRegular R a Q, g Λ = dPrime R a d Q Λ := by
  obtain ⟨P, hP, hQP⟩ := exists_parabolic_of_mem_faces hR hQ
  rw [dPrime_eq_dPrime_const hR hd hP hQP]
  exact dPrime_smooth hR ha hQ (hd.1 P hP)

end Langlands.Endoscopy.Weighted
