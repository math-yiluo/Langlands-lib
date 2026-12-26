import Langlands.Endoscopy.Weighted.GradedBlock
import Langlands.Endoscopy.Weighted.GradedLawProof
import Langlands.Endoscopy.Weighted.UnipotentBijectionProof
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof
import Langlands.LocalField.ValuativeInfinite
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Proof of the projection of radical Haar measure and commutators to a graded block -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe t u

namespace GradedLaw

variable {F : Type t} [Field F] {n : ℕ} (P : GradedLaw F n)

/-- The polynomial matrix `A` evaluated at `t` acts as the dilation by `1 + t` after `L`. -/
theorem A_eval_mulVec (t : F) (x : Fin n → F) :
    (P.A.map (Polynomial.eval t)).mulVec x = dilate P.w (1 + t) (P.L.mulVec x) := by
  funext i
  simp [Matrix.mulVec, dotProduct, GradedLaw.A, dilate, Finset.mul_sum, mul_assoc]

/-- At the parameter `z - 1` the displacement is the product of the inverse image of `x`
under `D_z L` with `x`. -/
theorem Δ_sub_one (z : F) (x : Fin n → F) :
    P.Δ (z - 1) x = P.mul (-(dilate P.w z (P.L.mulVec x))) x := by
  have hz : (1 : F) + (z - 1) = z := by ring
  funext j
  simp only [GradedLaw.Δ, displacement, GradedLaw.mul, A_eval_mulVec, hz]

end GradedLaw

namespace GradedBlock

variable {F : Type t} [Field F] [TopologicalSpace F]
  {U : Type u} [Group U] [TopologicalSpace U] {n : ℕ} (D : GradedBlock F U n)

/-- The chart takes `0` to the identity. -/
theorem E_zero : D.E 0 = 1 := by
  have h0 : D.law.mul 0 0 = 0 := funext fun j => D.law.left 0 j
  have h := D.mul 0 0
  rw [h0] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem proj_eq_E_logProj (u : U) : D.proj u = D.E (D.logProj u) := by
  simp [logProj]

/-- `u E(π u)⁻¹` lies in the kernel of the retraction. -/
theorem proj_mul_inv_E_logProj (u : U) : D.proj (u * (D.E (D.logProj u)).val⁻¹) = 1 := by
  rw [map_mul, map_inv, D.retract, ← D.proj_eq_E_logProj, mul_inv_cancel]

/-- The projected logarithm of a left translate by a chart point is given by the
graded law. -/
theorem logProj_E_mul (x : Fin n → F) (u : U) :
    D.logProj ((D.E x).val * u) = D.law.mul x (D.logProj u) := by
  rw [logProj, map_mul, D.retract, D.proj_eq_E_logProj u, ← D.mul, Homeomorph.symm_apply_apply]

/-- The projected commutator with a compatible automorphism. -/
theorem logProj_action (a : U ≃ₜ* U) (z : F) (ha : D.Action a z) (u : U) :
    D.logProj (a u⁻¹ * u) =
      D.law.mul (-(dilate D.law.w z (D.law.L.mulVec (D.logProj u)))) (D.logProj u) := by
  have hk1 := D.proj_mul_inv_E_logProj u
  have hu : u = (u * (D.E (D.logProj u)).val⁻¹) * (D.E (D.logProj u)).val := by
    rw [inv_mul_cancel_right]
  have hau : D.proj (a u) = D.E (dilate D.law.w z (D.law.L.mulVec (D.logProj u))) := by
    conv_lhs => rw [hu]
    rw [map_mul a, map_mul, ha.1 _ hk1, ha.2, one_mul]
  have h : D.proj (a u⁻¹ * u) = D.E (D.law.mul (-(dilate D.law.w z
      (D.law.L.mulVec (D.logProj u)))) (D.logProj u)) := by
    rw [map_inv, map_mul, map_inv, hau, D.mul, D.neg, ← D.proj_eq_E_logProj]
  rw [logProj, h, Homeomorph.symm_apply_apply]

/-- A vector fixed by the kernel: its inverse orbit is computed by the projected logarithm. -/
theorem orbit_logProj {κ : Type} (ρ : U →* Module.End F (κ → F)) (v : κ → F)
    (hfix : ∀ u, D.proj u = 1 → ρ u v = v) (f : (Fin n → F) → κ → F)
    (hf : ∀ x, f x = ρ (D.E x).val⁻¹ v) (u : U) : f (D.logProj u) = ρ u⁻¹ v := by
  have hk1 := D.proj_mul_inv_E_logProj u
  have hk : D.proj (u * (D.E (D.logProj u)).val⁻¹)⁻¹ = 1 := by rw [map_inv, hk1, inv_one]
  have e : u⁻¹ = (D.E (D.logProj u)).val⁻¹ * (u * (D.E (D.logProj u)).val⁻¹)⁻¹ := by
    group
  rw [e, map_mul, Module.End.mul_apply, hfix _ hk, hf]

end GradedBlock

/-- `GradedBlockStatement` from the graded filtration of `GradedLawStatement`. -/
theorem gradedBlock_of_gradedLaw (hlaw : GradedLawStatement.{t}) :
    GradedBlockStatement.{t, u} := by
  intro F _ _ _ _ _ _ U _ _ _ _ _ _ n D du _ _ ν _
  refine ⟨?_, ?_, ?_⟩
  · have : SecondCountableTopology F :=
      HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
    have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
    obtain ⟨m, W, hW0, hWm, hWanti, hWmul, -⟩ := (hlaw D.law).2.2
    set μ : Measure (Fin n → F) := Measure.pi fun _ => ν with hμ
    have hlog : Measurable D.logProj :=
      (D.E.symm.continuous.comp (map_continuous D.proj)).measurable
    -- left translation by a chart point is triangular with identity linear part
    have hpres : ∀ y, MeasurePreserving (fun x => D.law.mul x y) μ μ := by
      intro y
      refine UnipotentBijection.measurePreserving_of_triangular F m μ W hW0 hWm hWanti _ ?_ ?_
      · refine (continuous_pi fun j => (MvPolynomial.continuous_eval (D.law.p j)).comp
          (continuous_pi fun i => ?_)).measurable
        cases i with
        | inl j => exact continuous_apply j
        | inr j => exact continuous_const
      · intro i x w hw
        have h := hWmul i x y w 0 hw (W i).zero_mem
        rw [add_zero, add_zero] at h
        exact h
    refine ⟨hlog, Measure.AbsolutelyContinuous.mk fun Z hZ hZ0 => ?_⟩
    rw [Measure.map_apply hlog hZ]
    set S := D.logProj ⁻¹' Z with hSdef
    have hS : MeasurableSet S := hlog hZ
    let G : (Fin n → F) × U → U := fun p => (D.E p.1).val * p.2
    have hG : Measurable G :=
      ((continuous_subtype_val.comp (D.E.continuous.comp continuous_fst)).mul
        continuous_snd).measurable
    have hT : MeasurableSet (G ⁻¹' S) := hG hS
    have h1 : (μ.prod du) (G ⁻¹' S) = du S * μ Set.univ := by
      rw [Measure.prod_apply hT]
      have e : ∀ x, du (Prod.mk x ⁻¹' (G ⁻¹' S)) = du S := fun x =>
        measure_preimage_mul du (D.E x).val S
      simp_rw [e, lintegral_const]
    have h2 : (μ.prod du) (G ⁻¹' S) = 0 := by
      rw [Measure.prod_apply_symm hT]
      have e : ∀ u, μ ((fun x => (x, u)) ⁻¹' (G ⁻¹' S)) = 0 := by
        intro u
        have e' : (fun x => (x, u)) ⁻¹' (G ⁻¹' S) =
            (fun x => D.law.mul x (D.logProj u)) ⁻¹' Z := by
          ext x
          simp only [Set.mem_preimage, G, S, D.logProj_E_mul]
        rw [e', (hpres _).measure_preimage hZ.nullMeasurableSet, hZ0]
      simp [e]
    have h3 : du S * μ Set.univ = 0 := h1.symm.trans h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
  · intro a z ha u
    rw [D.logProj_action a z ha u, GradedLaw.Δ_sub_one]
  · intro κ _ ρ v hv hfix f hf
    refine ⟨?_, fun u => D.orbit_logProj ρ v hfix _ hf u⟩
    by_contra h
    apply hv
    have h0 := hf 0
    simp only [D.E_zero, OneMemClass.coe_one, inv_one, map_one, Module.End.one_apply] at h0
    rw [← h0]
    funext j
    by_contra hj
    exact h ⟨j, hj⟩

/-- The projection of radical Haar measure and commutators to a graded block. -/
theorem gradedBlock : GradedBlockStatement.{t, u} :=
  gradedBlock_of_gradedLaw gradedLaw

end Langlands.Endoscopy.Weighted.Unramified.RankOne
