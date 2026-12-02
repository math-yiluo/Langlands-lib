import Langlands.Shimura.Unitary.HarrisDistinguishedLieFactor
import Mathlib.Topology.Algebra.Group.Units

/-! # The compact subgroup of the distinguished derived factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

private theorem correctedComplexHom_eq_smul (r : ℕ) (z : ℂ) :
    correctedComplexHom n r z =
      ((star z + z) / 2) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        ((star z - z) / 2) • signatureMatrix n r := by
  ext a b
  by_cases hab : a = b
  · subst b
    simp only [correctedComplexHom_apply, Matrix.diagonal_apply_eq, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, signatureMatrix, smul_eq_mul]
    split_ifs <;> ring
  · simp [correctedComplexHom_apply, Matrix.diagonal_apply_ne _ hab, signatureMatrix,
      Matrix.one_apply_ne hab]

/-- The block commutation at the distinguished place characterizes membership in `K_∞`. -/
theorem mem_harrisKInfinity_of_commute {g : HarrisRealGroup n I d}
    (hg : (((g.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d) *
        signatureMatrix n (n - 1) = signatureMatrix n (n - 1) *
      (((g.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d)) :
    g ∈ harrisKInfinity n I d := by
  rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer, Subgroup.mem_centralizer_iff]
  rintro _ ⟨z, rfl⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    funext j
    change correctedComplexHom n (if j = d then n - 1 else n) (z : ℂ) *
        (g.val.1 : I → Matrix (Fin n) (Fin n) ℂ) j =
      (g.val.1 : I → Matrix (Fin n) (Fin n) ℂ) j *
        correctedComplexHom n (if j = d then n - 1 else n) (z : ℂ)
    by_cases hj : j = d
    · subst j
      rw [ite_eq_left rfl, correctedComplexHom_eq_smul]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hg]
    · rw [ite_eq_right hj, correctedComplexHom_apply]
      have hz : (fun a : Fin n => if a.val < n then star (z : ℂ) else z) =
          fun _ => star (z : ℂ) := by funext a; simp [a.isLt]
      rw [hz, ← Matrix.smul_one_eq_diagonal]
      simp
  · exact mul_comm _ _

private def compactMatrixUnit :
    specialUnitaryCompact n (n - 1) →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  Unitary.toUnits.comp
    ((Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup).comp
      (specialUnitaryCompact n (n - 1)).subtype)

private def distinguishedMatrixUnit :
    specialUnitaryCompact n (n - 1) →* (I → Matrix (Fin n) (Fin n) ℂ)ˣ :=
  MulEquiv.piUnits.symm.toMonoidHom.comp
    ((MonoidHom.mulSingle (fun _ : I => (Matrix (Fin n) (Fin n) ℂ)ˣ) d).comp compactMatrixUnit)

private theorem distinguishedMatrixUnit_apply (g : specialUnitaryCompact n (n - 1)) (j : I) :
    (distinguishedMatrixUnit d g : I → Matrix (Fin n) (Fin n) ℂ) j =
      Pi.mulSingle (M := fun _ => Matrix (Fin n) (Fin n) ℂ) d
        (↑(g : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) j := by
  by_cases hj : j = d
  · subst j
    change ((Pi.mulSingle (M := fun _ => (Matrix (Fin n) (Fin n) ℂ)ˣ) d (compactMatrixUnit g) d) :
      Matrix (Fin n) (Fin n) ℂ) = _
    simp [compactMatrixUnit]
  · change ((Pi.mulSingle (M := fun _ => (Matrix (Fin n) (Fin n) ℂ)ˣ) d (compactMatrixUnit g) j) :
      Matrix (Fin n) (Fin n) ℂ) = _
    simp [Pi.mulSingle_eq_of_ne hj]

/-- The compact group `S(U(n - 1) × U(1))` embeds in `K_∞` by placing its matrix at `d`,
with identity matrices at the other places and multiplier one. -/
def harrisDistinguishedCompact : specialUnitaryCompact n (n - 1) →* harrisKInfinity n I d := by
  let f : specialUnitaryCompact n (n - 1) →* (I → Matrix (Fin n) (Fin n) ℂ)ˣ × ℝˣ :=
    (distinguishedMatrixUnit d).prod (1 : specialUnitaryCompact n (n - 1) →* ℝˣ)
  let g : specialUnitaryCompact n (n - 1) →* HarrisRealGroup n I d :=
    f.codRestrict _ (fun k => by
      rw [(harrisArchimedeanInvolution n I d).mem_similitudes_iff]
      funext j
      change (distinguishedMatrixUnit d k : I → Matrix (Fin n) (Fin n) ℂ) j *
        signatureAdjoint n (if j = d then n - 1 else n)
          ((distinguishedMatrixUnit d k : I → Matrix (Fin n) (Fin n) ℂ) j) = 1
      rw [distinguishedMatrixUnit_apply]
      by_cases hj : j = d
      · subst j
        simp only [Pi.mulSingle_eq_same]
        let u : Matrix (Fin n) (Fin n) ℂ := ↑(k : Matrix.specialUnitaryGroup (Fin n) ℂ)
        let J := signatureMatrix n (n - 1)
        have hk : u * J = J * u := k.property
        have hu : u * star u = 1 := k.val.property.1.2
        change u * (J * star u * J) = 1
        rw [← mul_assoc, ← mul_assoc, hk, mul_assoc J, hu, mul_one, signatureMatrix_sq]
      · rw [Pi.mulSingle_eq_of_ne hj, (signatureAdjoint _ _).apply_one, mul_one])
  exact g.codRestrict _ (fun k => mem_harrisKInfinity_of_commute d (by
    change (distinguishedMatrixUnit d k : I → Matrix (Fin n) (Fin n) ℂ) d * _ =
      _ * (distinguishedMatrixUnit d k : I → Matrix (Fin n) (Fin n) ℂ) d
    rw [distinguishedMatrixUnit_apply, Pi.mulSingle_eq_same]
    exact k.property))

@[simp] theorem harrisDistinguishedCompact_multiplier (k : specialUnitaryCompact n (n - 1)) :
    (harrisArchimedeanInvolution n I d).multiplier (harrisDistinguishedCompact d k) = 1 := rfl

@[simp] theorem harrisDistinguishedCompact_matrices (k : specialUnitaryCompact n (n - 1)) (j : I) :
    (((harrisDistinguishedCompact d k).val.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
      I → Matrix (Fin n) (Fin n) ℂ) j = Pi.mulSingle (M := fun _ => Matrix (Fin n) (Fin n) ℂ) d
        (↑(k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) j :=
  distinguishedMatrixUnit_apply d k j

theorem harrisDistinguishedCompact_injective :
    Function.Injective (harrisDistinguishedCompact (n := n) d) := by
  intro k k' h
  apply Subtype.ext
  apply Subtype.ext
  simpa only [harrisDistinguishedCompact_matrices, Pi.mulSingle_eq_same] using
    congrArg (fun g : harrisKInfinity n I d =>
      (g.val.val.1 : I → Matrix (Fin n) (Fin n) ℂ) d) h

theorem continuous_harrisDistinguishedCompact :
    Continuous (harrisDistinguishedCompact (n := n) d) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun k => (distinguishedMatrixUnit d k, (1 : ℝˣ)))
  apply Continuous.prodMk _ continuous_const
  have hval : Continuous (fun k : specialUnitaryCompact n (n - 1) =>
      (↑(k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hunit : Continuous (compactMatrixUnit (n := n)) :=
    Units.continuous_iff.mpr ⟨hval, continuous_star.comp hval⟩
  exact ContinuousMulEquiv.piUnits.symm.continuous.comp ((continuous_mulSingle d).comp hunit)

/-- Entrywise tangent curves in the compact special unitary group are sent to Harris
compact tangent curves. -/
theorem isHarrisTangent_harrisDistinguishedCompact
    (γ : ℝ → specialUnitaryCompact n (n - 1)) (X : sl (Fin n) ℂ) (hγ : γ 0 = 1)
    (hX : ∀ a b, HasDerivAt
      (fun t => (↑(γ t : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a b)
      ((X : Matrix (Fin n) (Fin n) ℂ) a b) 0) :
    IsHarrisTangent n I d (fun t => (harrisDistinguishedCompact d (γ t) : HarrisRealGroup n I d))
      (harrisDistinguishedLie d X) := by
  refine ⟨?_, ?_, ?_⟩
  · change (harrisDistinguishedCompact d (γ 0) : HarrisRealGroup n I d) = 1
    rw [hγ, map_one]
    rfl
  · simpa only [harrisDistinguishedCompact_multiplier, harrisDistinguishedLie_factor,
      Units.val_one, Complex.ofReal_one] using (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  · intro j a b
    simp only [harrisDistinguishedCompact_matrices, harrisDistinguishedLie_matrices]
    by_cases hj : j = d
    · subst j
      simpa only [Pi.mulSingle_eq_same, Pi.single_eq_same] using hX a b
    · simpa only [Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj, Matrix.zero_apply] using
        (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℂ) a b))

/-- The compact inclusion intertwines the adjoint actions on the distinguished Lie factor. -/
theorem harrisAd_harrisDistinguishedCompact (k : specialUnitaryCompact n (n - 1))
    (X Y : sl (Fin n) ℂ)
    (hY : (Y : Matrix (Fin n) (Fin n) ℂ) =
      (↑(k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (X : Matrix (Fin n) (Fin n) ℂ) *
        star (↑(k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) :
    harrisAd n I d (harrisDistinguishedCompact d k) (harrisDistinguishedLie d X) =
      harrisDistinguishedLie d Y := by
  apply HarrisLieAlgebra.ext
  · rw [harrisAd_apply]
    change (1 : ℂ) * 0 * 1 = 0
    simp
  · funext j
    simp only [matrices_harrisAd, Pi.mul_apply, harrisDistinguishedLie_matrices]
    change (((harrisDistinguishedCompact d k).val.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
      I → Matrix (Fin n) (Fin n) ℂ) j *
      Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) d ↑X j *
        ((↑(harrisDistinguishedCompact d k)⁻¹ : HarrisRealGroup n I d).val.1 :
          I → Matrix (Fin n) (Fin n) ℂ) j =
        Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) d ↑Y j
    rw [← map_inv, harrisDistinguishedCompact_matrices, harrisDistinguishedCompact_matrices]
    by_cases hj : j = d
    · subst j
      rw [Pi.mulSingle_eq_same, Pi.single_eq_same, Pi.mulSingle_eq_same, Pi.single_eq_same]
      change (↑(k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (X : Matrix (Fin n) (Fin n) ℂ) *
        star (↑(k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = ↑Y
      exact hY.symm
    · simp [Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj]

/-- The distinguished trace-zero special unitary real Lie algebra lies in the Harris real
form, with zero infinitesimal multiplier. -/
theorem harrisDistinguishedLie_mem_realForm (X : sl (Fin n) ℂ)
    (hX : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n (n - 1) +
      signatureMatrix n (n - 1) * (X : Matrix (Fin n) (Fin n) ℂ) = 0) :
    harrisDistinguishedLie d X ∈ harrisRealForm n I d := by
  refine ⟨by simp, ?_⟩
  funext j
  simp only [harrisDistinguishedLie_factor, Complex.zero_re, map_zero, Pi.zero_apply]
  change Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) d ↑X j +
    signatureAdjoint n (if j = d then n - 1 else n)
      (Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) d ↑X j) = 0
  by_cases hj : j = d
  · subst j
    simp only [Pi.single_eq_same]
    change (X : Matrix (Fin n) (Fin n) ℂ) + signatureMatrix n (n - 1) *
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * signatureMatrix n (n - 1) = 0
    simpa only [mul_add, ← mul_assoc, signatureMatrix_sq, one_mul, mul_zero, add_comm] using
      congrArg (fun Z => signatureMatrix n (n - 1) * Z) hX
  · rw [Pi.single_eq_of_ne hj, (signatureAdjoint _ _).apply_zero, add_zero]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (harrisKInfinity n I d) V}
    {π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Restriction to the distinguished pair preserves the Harish-Chandra module conditions. -/
theorem isSpecialUnitaryGKModule_restrict (h : (harrisPair n I d).IsGKModule ρ π) :
    IsSpecialUnitaryGKModule n (n - 1) (ρ.comp (harrisDistinguishedCompact d))
      (π.comp (harrisDistinguishedLie d)) := by
  refine ⟨?_, fun v ℓ => (h.2.1 v ℓ).comp (continuous_harrisDistinguishedCompact d), ?_, ?_⟩
  · intro v
    let : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := h.1 v
    apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan ρ v)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan ρ (harrisDistinguishedCompact d k) v
  · intro γ X hγ hX v ℓ
    exact h.2.2.1 (fun t => harrisDistinguishedCompact d (γ t)) (harrisDistinguishedLie d X)
      (isHarrisTangent_harrisDistinguishedCompact d γ X hγ hX) v ℓ
  · intro k X Y hY v
    have hc := h.2.2.2 (harrisDistinguishedCompact d k) (harrisDistinguishedLie d X) v
    change _ = π (harrisAd n I d (harrisDistinguishedCompact d k) (harrisDistinguishedLie d X)) _ at hc
    rwa [harrisAd_harrisDistinguishedCompact d k X Y hY] at hc

/-- The essential unitary twist disappears upon restriction to the distinguished derived
factor because the multiplier there is one. -/
theorem isSpecialUnitaryUnitarizable_restrict (h : IsHarrisEssentiallyUnitarizable ρ π) :
    IsSpecialUnitaryUnitarizable n (n - 1) (ρ.comp (harrisDistinguishedCompact d))
      (π.comp (harrisDistinguishedLie d)) := by
  obtain ⟨t, b, hb, hπ⟩ := h
  refine ⟨⟨b, ?_⟩, ?_⟩
  · intro k v w
    simpa using hb (harrisDistinguishedCompact d k) v w
  · intro X hX v w
    simpa using hπ (harrisDistinguishedLie d X) (harrisDistinguishedLie_mem_realForm d X hX) v w

end Langlands.Shimura
