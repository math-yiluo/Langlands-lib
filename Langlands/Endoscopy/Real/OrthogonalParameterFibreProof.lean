import Langlands.Endoscopy.Real.OrthogonalParameterFibreStatement
import Langlands.Endoscopy.Real.OrthogonalParityProof
import Langlands.Endoscopy.Parameter.ParameterConjugationProof
import Mathlib.Data.Set.Card

/-! # The special classes over an even orthogonal parameter -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter

universe u

namespace OrthogonalSection

variable {m : ℕ} {Γ : Type u} [Group Γ] {χ : Γ →* ℤˣ}
  {P : (Γ →* ComplexGL (2 * (m + 1))) → Prop}

/-- Lift conjugation by the reflection through the standard realization. -/
private theorem exists_reflection (φ : OrthogonalSection m χ) :
    ∃ ψ : OrthogonalSection m χ, φ.Intertwines ψ 1 (-1) := by
  obtain ⟨e, he⟩ := (orthogonalSection m χ).1
  let t := assemble m (1 : ℂˣ) ⟨1, -1⟩
  let r := (MulAut.conj t).toMonoidHom.comp φ.toFull
  have hd (γ : Γ) : (det m (1 : ℂˣ) (r γ)).val = ((χ γ : ℤ) : ℂ) := by
    change (det m (1 : ℂˣ) (t * φ.toFull γ * t⁻¹)).val = _
    rw [map_mul, map_mul, map_inv, mul_comm _ (det _ _ (φ.toFull γ)),
      mul_inv_cancel_right, ← he φ]
    exact (e φ).property γ
  obtain ⟨ψ, hψ⟩ := e.surjective ⟨r, hd⟩
  refine ⟨ψ, (((orthogonalSection m χ).2 φ).2.1 ψ ⟨1, -1⟩).mp ?_⟩
  intro γ
  rw [← he ψ, hψ]
  change t * φ.toFull γ = t * φ.toFull γ * t⁻¹ * t
  rw [inv_mul_cancel_right]

/-- A transporter of sign `a` gives special conjugacy after `a` acts on the dual coordinate. -/
private theorem translated_class_eq_iff (φ τ : Rep m χ P) (a : ℤˣ)
    (ha : ∀ γ, dualAction m a (φ.val.val γ).left = (τ.val.val γ).left) (ψ : Rep m χ P) :
    Quotient.mk (specialConjugacy m χ P) τ = Quotient.mk _ ψ ↔
      ∃ h, φ.val.Intertwines ψ.val h a := by
  rw [Quotient.eq]
  change (∃ h : dual m, ∀ γ, SemidirectProduct.inl h * τ.val.val γ =
    ψ.val.val γ * SemidirectProduct.inl h) ↔ _
  apply exists_congr
  intro h
  apply forall_congr'
  intro γ
  have hr : (ψ.val.val γ).right = γ := DFunLike.congr_fun ψ.val.property γ
  rw [ha]
  constructor
  · intro he
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, hr] using
      congrArg SemidirectProduct.left he
  · intro he
    apply SemidirectProduct.ext
    · simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, hr] using he
    · have ht : (τ.val.val γ).right = γ := DFunLike.congr_fun τ.val.property γ
      simp [ht, hr]

private theorem standardClass_eq_iff (φ ψ : Rep m χ P) :
    standardClass m χ P (Quotient.mk _ φ) = standardClass m χ P (Quotient.mk _ ψ) ↔
      ∃ h a, φ.val.Intertwines ψ.val h a := by
  unfold standardClass
  rw [Quotient.lift_mk, Quotient.lift_mk, Quotient.eq]
  exact (orthogonalParity m χ).2 φ.val ψ.val

/-- The fibre consists of the original and reflected classes, equal exactly under stability. -/
private theorem fibre_eq_pair (φ τ : Rep m χ P) (ht : φ.val.Intertwines τ.val 1 (-1)) :
    {x | standardClass m χ P x = standardClass m χ P (Quotient.mk _ φ)} =
      {Quotient.mk _ φ, Quotient.mk _ τ} ∧
    (Quotient.mk (specialConjugacy m χ P) φ = Quotient.mk _ τ ↔ φ.val.Stable) := by
  have hp := translated_class_eq_iff φ φ 1 (fun γ => by rw [map_one, MulAut.one_apply])
  have hn := translated_class_eq_iff φ τ (-1) (fun γ => by
    simpa only [one_mul, map_one, mul_one] using ht γ)
  refine ⟨?_, eq_comm.trans (hn φ)⟩
  apply Set.ext
  intro x
  obtain ⟨ψ, rfl⟩ := Quotient.exists_rep x
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm,
    standardClass_eq_iff, eq_comm.trans (hp ψ), eq_comm.trans (hn ψ)]
  constructor
  · rintro ⟨h, a, ha⟩
    rcases Int.units_eq_one_or a with rfl | rfl
    · exact Or.inl ⟨h, ha⟩
    · exact Or.inr ⟨h, ha⟩
  · rintro (⟨h, hh⟩ | ⟨h, hh⟩)
    · exact ⟨h, 1, hh⟩
    · exact ⟨h, -1, hh⟩

/-- The range and the fibre calculation only require invariance of the test under
simultaneous change of basis. -/
private theorem expected_fibres (m : ℕ) (χ : Γ →* ℤˣ)
    (P : (Γ →* ComplexGL (2 * (m + 1))) → Prop)
    (hP : ∀ (ρ σ : Γ →* ComplexGL (2 * (m + 1))) (g : ComplexGL (2 * (m + 1))),
      (∀ γ, g * ρ γ = σ γ * g) → (P ρ ↔ P σ)) :
    HasExpectedFibres m χ P := by
  constructor
  · intro c
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨φ, rfl⟩ := Quotient.exists_rep x
      exact ⟨⟨φ.val.toGL, φ.property⟩, rfl,
        ((orthogonalParity m χ).1 _).mpr ⟨φ.val, 1, fun γ => by simp⟩⟩
    · rintro ⟨ρ, rfl, hρ⟩
      obtain ⟨φ, g, hg⟩ := ((orthogonalParity m χ).1 ρ.val).mp hρ
      have hφ := (hP φ.toGL ρ.val g hg).mpr ρ.property
      exact ⟨Quotient.mk _ ⟨φ, hφ⟩, Quotient.sound ⟨g, hg⟩⟩
  · intro φ
    obtain ⟨ψ, hψ⟩ := exists_reflection φ.val
    obtain ⟨g, hg⟩ := ((orthogonalParity m χ).2 φ.val ψ).mpr ⟨1, -1, hψ⟩
    let τ : Rep m χ P := ⟨ψ, (hP φ.val.toGL ψ.toGL g hg).mp φ.property⟩
    obtain ⟨hf, hs⟩ := fibre_eq_pair φ τ hψ
    let F := {x | standardClass m χ P x = standardClass m χ P (Quotient.mk _ φ)}
    change Finite ↥F ∧ (φ.val.Stable → F.ncard = 1) ∧ (¬ φ.val.Stable → F.ncard = 2)
    rw [show F = _ from hf]
    refine ⟨(Set.finite_singleton _ |>.insert _).to_subtype, ?_, ?_⟩
    · intro h
      rw [hs.mpr h, Set.pair_eq_singleton, Set.ncard_singleton]
    · exact fun h => Set.ncard_pair (mt hs.mp h)

end OrthogonalSection

open OrthogonalSection

/-- Both local parameter maps have the prescribed image, with one special lift for
an outer-stable class and two otherwise. -/
theorem orthogonalParameterFibre : OrthogonalParameterFibreStatement.{u} := by
  intro m k W _ _ χ
  obtain ⟨hl, ha⟩ := parameterConjugation k W (2 * (m + 1))
  exact ⟨expected_fibres m (lSign k χ) _ (fun ρ σ g h => (hl ρ σ g h).2.2.2.2),
    expected_fibres m (aSign k χ) _ (fun ρ σ g h => (ha ρ σ g h).2.2.2.2.2)⟩

end Langlands.Endoscopy.Real
