import Langlands.Endoscopy.Weighted.FaceReduction
import Langlands.LinearAlgebra.GMFamiliesTheta

/-! # The regular set of `d'_Q` is open and dense -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Filter Classical
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
/-- The Gram dual of an independent family is independent. -/
theorem linearIndependent_gramDual {ι : Type*} [Fintype ι] (v : ι → E)
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (gramDual v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun x => ⟪x, v j⟫) hg
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [inner_gramDual_ne v hv hij, mul_zero])
    (fun h' => absurd (Finset.mem_univ j) h'), inner_gramDual_self v hv, mul_one] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- `θ` of an independent family does not vanish where no factor vanishes. -/
theorem thetaOf_ne_zero {b : Submodule ℝ E} {ι : Type*} [Fintype ι] (v : ι → b)
    (hv : LinearIndependent ℝ v) (μ : StrongDual ℝ b) (hμ : ∀ i, μ (v i) ≠ 0) :
    thetaOf b v μ ≠ 0 := by
  have hv' : LinearIndependent ℝ (fun i => (v i : E)) :=
    hv.map' b.subtype (Submodule.ker_subtype b)
  have hvol : gramVolume (fun i => (v i : E)) ≠ 0 := (gramVolume_ne_zero_iff _).mpr hv'
  unfold thetaOf
  refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hvol)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hμ i))

theorem continuous_restrictParam_apply {b : Submodule ℝ E} (x : b) :
    Continuous fun Λ : StrongDual ℝ a => restrictParam a b Λ x :=
  (ContinuousLinearMap.apply ℝ ℝ (a.orthogonalProjectionOnto (x : E))).continuous

theorem continuous_thetaOf_restrictParam {b : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (v : ι → b) : Continuous fun Λ : StrongDual ℝ a => thetaOf b v (restrictParam a b Λ) := by
  unfold thetaOf
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_restrictParam_apply (v i))))

/-- Away from finitely many proper hyperplanes, no evaluation at a nonzero vector of a subspace
vanishes. -/
theorem dense_restrictParam_ne_zero {b : Submodule ℝ E} (hba : b ≤ a) {ι : Type*} [Fintype ι]
    (v : ι → b) (hv : ∀ i, v i ≠ 0) :
    Dense {Λ : StrongDual ℝ a | ∀ i, restrictParam a b Λ (v i) ≠ 0} := by
  let l (i : ι) : StrongDual ℝ a →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Submodule.inclusion hba (v i))
  have hn : ∀ i ∈ (Finset.univ : Finset ι), l i ≠ 0 := by
    intro i _ hz
    have h0 : l i (innerSL ℝ (Submodule.inclusion hba (v i))) = 0 := by rw [hz]; rfl
    change innerSL ℝ (Submodule.inclusion hba (v i)) (Submodule.inclusion hba (v i)) = 0 at h0
    rw [innerSL_apply_apply, inner_self_eq_zero] at h0
    exact hv i (by simpa using congrArg Subtype.val h0)
  have h := dense_nonzero_forms (V := StrongDual ℝ a) Finset.univ l hn
  refine h.mono fun Λ hΛ i => ?_
  rw [restrictParam_apply_inclusion hba]
  exact hΛ i (Finset.mem_univ i)

/-- The parameters at which `θ` of an independent family of a subspace does not vanish form an
open dense set. -/
theorem isOpen_dense_thetaOf {b : Submodule ℝ E} (hba : b ≤ a) {ι : Type*} [Fintype ι]
    (v : ι → b) (hv : LinearIndependent ℝ v) :
    IsOpen {Λ : StrongDual ℝ a | thetaOf b v (restrictParam a b Λ) ≠ 0} ∧
      Dense {Λ : StrongDual ℝ a | thetaOf b v (restrictParam a b Λ) ≠ 0} :=
  ⟨isOpen_ne_fun (continuous_thetaOf_restrictParam v) continuous_const,
    (dense_restrictParam_ne_zero hba v hv.ne_zero).mono fun _ hΛ =>
      thetaOf_ne_zero v hv _ hΛ⟩

/-- The parameters at which `θ_P` of a chamber does not vanish form an open dense set. -/
theorem isOpen_dense_theta {R' : Finset E} {b : Submodule ℝ E} (hR' : IsRootSet R')
    (hb' : IsLeviSpace R' b) (hba : b ≤ a) {S : Finset E} (hS : S ∈ parabolics R' b) :
    IsOpen {Λ : StrongDual ℝ a | theta b S (restrictParam a b Λ) ≠ 0} ∧
      Dense {Λ : StrongDual ℝ a | theta b S (restrictParam a b Λ) ≠ 0} :=
  isOpen_dense_thetaOf hba _ (simpleRoots_independent hR' hb' hS)

/-- The parameters at which `θ̂_P` of a chamber does not vanish form an open dense set. -/
theorem isOpen_dense_thetaHat {R' : Finset E} {b : Submodule ℝ E} (hR' : IsRootSet R')
    (hb' : IsLeviSpace R' b) (hba : b ≤ a) {S : Finset E} (hS : S ∈ parabolics R' b) :
    IsOpen {Λ : StrongDual ℝ a | thetaHat S (restrictParam a b Λ) ≠ 0} ∧
      Dense {Λ : StrongDual ℝ a | thetaHat S (restrictParam a b Λ) ≠ 0} := by
  simp only [thetaHat_eq_thetaOf_gramDual]
  exact isOpen_dense_thetaOf hba _
    (linearIndependent_gramDual _ (simpleRoots_independent hR' hb' hS))

omit [FiniteDimensional ℝ E] in
/-- A finite intersection of open dense sets is dense. -/
theorem dense_biInter_finset_of_isOpen {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → Set X) (ho : ∀ i ∈ s, IsOpen (f i)) (hd : ∀ i ∈ s, Dense (f i)) :
    Dense (⋂ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.set_biInter_insert]
    exact (hd j (Finset.mem_insert_self j s)).inter_of_isOpen_left
      (ih (fun i hi => ho i (Finset.mem_insert_of_mem hi))
        (fun i hi => hd i (Finset.mem_insert_of_mem hi)))
      (ho j (Finset.mem_insert_self j s))

theorem primeRegular_eq_biInter (Q : Finset E) :
    primeRegular R a Q = ⋂ Q' ∈ (faces R a).filter (· ⊆ Q),
      ({Λ | thetaHat (Q ∩ leviRoots R Q') (restrictParam a (faceSpace R a Q) Λ) ≠ 0} ∩
        {Λ | theta (faceSpace R a Q') Q' (restrictParam a (faceSpace R a Q') Λ) ≠ 0}) := by
  ext Λ
  simp [primeRegular]

/-- **The regular set of `d'_Q` is open and dense.** -/
theorem isOpen_dense_primeRegular (hR : IsRootSet R) (ha : IsLeviSpace R a) {Q : Finset E}
    (hQ : Q ∈ faces R a) : IsOpen (primeRegular R a Q) ∧ Dense (primeRegular R a Q) := by
  have hpieces : ∀ Q' ∈ (faces R a).filter (· ⊆ Q),
      IsOpen ({Λ : StrongDual ℝ a |
          thetaHat (Q ∩ leviRoots R Q') (restrictParam a (faceSpace R a Q) Λ) ≠ 0} ∩
        {Λ | theta (faceSpace R a Q') Q' (restrictParam a (faceSpace R a Q') Λ) ≠ 0}) ∧
      Dense ({Λ : StrongDual ℝ a |
          thetaHat (Q ∩ leviRoots R Q') (restrictParam a (faceSpace R a Q) Λ) ≠ 0} ∩
        {Λ | theta (faceSpace R a Q') Q' (restrictParam a (faceSpace R a Q') Λ) ≠ 0}) := by
    intro Q' hQ'
    obtain ⟨hf, hsub⟩ := Finset.mem_filter.mp hQ'
    have hb := isLeviSpace_faceSpace hR ha hQ
    have hQb := mem_parabolics_faceSpace hR hQ
    have hfb : Q' ∈ faces R (faceSpace R a Q) := (mem_faces_faceSpace_iff hR hsub).mpr hf
    have h₁ := isOpen_dense_thetaHat (isRootSet_leviRoots hR hfb)
      (isLeviSpace_leviRoots_of_mem_faces hR hb hfb) (faceSpace_le Q)
      (inter_leviRoots_mem_parabolics (Q := Q') hQb)
    have h₂ := isOpen_dense_theta hR (isLeviSpace_faceSpace hR ha hf) (faceSpace_le Q')
      (mem_parabolics_faceSpace hR hf)
    exact ⟨h₁.1.inter h₂.1, h₁.2.inter_of_isOpen_left h₂.2 h₁.1⟩
  rw [primeRegular_eq_biInter]
  refine ⟨isOpen_biInter_finset fun Q' hQ' => (hpieces Q' hQ').1, ?_⟩
  exact dense_biInter_finset_of_isOpen _ _ (fun Q' hQ' => (hpieces Q' hQ').1)
    (fun Q' hQ' => (hpieces Q' hQ').2)

end Langlands.Endoscopy.Weighted
