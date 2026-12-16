import Langlands.Endoscopy.Real.EvenParameterCentralizerStatement
import Langlands.Endoscopy.Real.FiniteIsometryCentralizerProof
import Langlands.Endoscopy.Real.ComponentCharacterExtensionProof
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Index

/-! # The determinant sequence for an even orthogonal parameter -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal

universe u v

section

variable {F : Type u} [Field F] [CharZero F] {m : ℕ} {d : Fˣ}
  {Γ : Type v} [Group Γ] (ρ : Γ →* full m d)

private theorem parameter_det (g : fullParameterCentralizer ρ) :
    (det m d g.val).val = ((parameterComponent ρ g : ℤ) : F) := by
  let e := MulEquiv.ofBijective (assemble m d) (assemble_bijective m d)
  have he : assemble m d (e.symm g.val) = g.val := e.apply_symm_apply _
  exact he ▸ det_assemble (e.symm g.val)

private theorem parameter_sign_iff (g : fullParameterCentralizer ρ) (s : ℤˣ) :
    parameterComponent ρ g = s ↔ (matrix g.val).det = ((s : ℤ) : F) := by
  rw [matrix_det, parameter_det]
  exact ⟨fun h => by rw [h], fun h => Units.ext (Int.cast_injective h)⟩

private theorem parameter_kernel :
    ∃ e : specialParameterCentralizer ρ ≃* (parameterComponent ρ).ker,
      ∀ g, (e g).val.val = g.val.val := by
  have hker (g : fullParameterCentralizer ρ) :
      g ∈ (parameterComponent ρ).ker ↔ g.val ∈ special m d := by
    rw [MonoidHom.mem_ker, parameter_sign_iff, Units.val_one, Int.cast_one, mem_special_iff]
  let e : specialParameterCentralizer ρ ≃* (parameterComponent ρ).ker :=
    { toFun := fun g => ⟨⟨g.val.val, g.property⟩, (hker _).mpr g.val.property⟩
      invFun := fun g => ⟨⟨g.val.val, (hker _).mp g.property⟩, g.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨e, fun _ => rfl⟩

omit [CharZero F] in
private theorem reflection_centralizes_iff (h : special m d) :
    h.val * epsilon m d ∈ fullParameterCentralizer ρ ↔
      ∀ x, h.val * (epsilon m d * ρ x * (epsilon m d)⁻¹) * h.val⁻¹ = ρ x := by
  rw [fullParameterCentralizer, Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  apply forall_congr'
  intro x
  rw [eq_comm, ← mul_inv_eq_iff_eq_mul, mul_inv_rev]
  simp only [mul_assoc]

private theorem parameter_surjective_iff :
    Function.Surjective (parameterComponent ρ) ↔ HasStableOrthogonalClass ρ := by
  have hneg (g : fullParameterCentralizer ρ) :
      parameterComponent ρ g = -1 ↔ ∃ h : special m d, g.val = h.val * epsilon m d := by
    rw [parameter_sign_iff, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact ((component_decomposition F m d).2.2.1 g.val).2.2.2
  constructor
  · intro hq
    obtain ⟨g, hg⟩ := hq (-1)
    obtain ⟨h, he⟩ := (hneg g).mp hg
    exact ⟨h, (reflection_centralizes_iff ρ h).mp (he ▸ g.property)⟩
  · rintro ⟨h, hh⟩ s
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨1, map_one _⟩
    let g : fullParameterCentralizer ρ :=
      ⟨h.val * epsilon m d, (reflection_centralizes_iff ρ h).mpr hh⟩
    exact ⟨g, (hneg g).mpr ⟨h, rfl⟩⟩

end

/-- The special centralizer is the component kernel. Stability is equivalent to
surjectivity and, with finiteness of the kernel, gives the character extension result. -/
theorem evenParameterCentralizer : EvenParameterCentralizerStatement.{u, v} := by
  intro F _ _ m d Γ _ ρ
  obtain ⟨e, he⟩ := parameter_kernel ρ
  have hq := parameter_surjective_iff ρ
  refine ⟨parameter_det ρ, ⟨e, he⟩, hq, ?_⟩
  intro hfin
  have hfull : Finite (fullParameterCentralizer ρ) :=
    (parameterComponent ρ).finite_iff_finite_ker_range.mpr
      ⟨Finite.of_equiv _ e.toEquiv, inferInstance⟩
  obtain ⟨_, hsq, hcomm⟩ := finiteIsometryCentralizer (form m d) (Set.range ρ) hfull
  refine ⟨hfull, hcomm, hsq, ?_⟩
  intro hstable
  let _ : CommGroup (fullParameterCentralizer ρ) :=
    { (inferInstance : Group (fullParameterCentralizer ρ)) with mul_comm := hcomm.is_comm.comm }
  exact componentCharacterExtension (parameterComponent ρ) (hq.mpr hstable)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int])

end Langlands.Endoscopy.Real
