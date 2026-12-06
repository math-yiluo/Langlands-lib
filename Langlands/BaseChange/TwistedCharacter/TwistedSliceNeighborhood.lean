import Langlands.BaseChange.TwistedCharacter.SemisimpleSliceTransporter
import Langlands.HarmonicAnalysis.UnitConjugation.LieSlicePrincipalAveraging

namespace Langlands.BaseChange

open Set HarmonicAnalysis.UnitConjugation

variable {F R : Type*} [NontriviallyNormedField F] [CompleteSpace F] [NormedRing R]
  [NormedAlgebra F R] [FiniteDimensional F R] [CompleteSpace R] (α : R ≃ₐ[F] R)

local notation "S" => adjointFixedAlgebra α

/-- The fixed-unit saturation of the translate of an identity neighborhood,
restricted to the submersion domain before saturation. -/
def twistedSliceFromIdentityNeighborhood (U : Set S) : Set S :=
  conjugationSaturation ((fun z : S => 1 + z) ⁻¹' U ∩ adjointConjugationDomain α)

/-- A semisimple automorphism has an invariant open fixed-algebra slice on which
every twisted intertwiner between two translated points is fixed. -/
theorem exists_twistedSliceNeighborhood (hα : Module.End.IsSemisimple α.toLinearMap) :
    ∃ V : Set S, IsOpen V ∧ 0 ∈ V ∧ V ⊆ adjointConjugationDomain α ∧
      (∀ u : Sˣ, ∀ y ∈ V, conjugationHomeomorph u y ∈ V) ∧
      (∀ x ∈ V, ∀ y ∈ V, ∀ r : R,
        r * (1 + x.val) = (1 + y.val) * α r → α r = r) := by
  obtain ⟨U, hU, hUone, hintertwiner⟩ := exists_sliceIntertwinerNeighborhood α hα
  let W : Set S := (fun z : S => 1 + z) ⁻¹' U ∩ adjointConjugationDomain α
  have hW : IsOpen W :=
    (hU.preimage (continuous_const.add continuous_id)).inter (isOpen_adjointConjugationDomain α)
  have hWzero : 0 ∈ W :=
    ⟨by simpa only [mem_preimage, add_zero] using hUone,
      zero_mem_adjointConjugationDomain α hα⟩
  refine ⟨twistedSliceFromIdentityNeighborhood α U,
    isOpen_iUnion (fun u => (conjugationHomeomorph u).isOpenMap _ hW),
    subset_conjugationSaturation W hWzero, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, z, hz, rfl⟩ := mem_conjugationSaturation_iff.mp hy
    exact adjointConjugationDomain_conjugation α u hz.2
  · exact fun u _ hy => conjugationSaturation_invariant W u hy
  · intro x hx y hy r hr
    obtain ⟨u, x₀, hx₀, rfl⟩ := mem_conjugationSaturation_iff.mp hx
    obtain ⟨v, y₀, hy₀, rfl⟩ := mem_conjugationSaturation_iff.mp hy
    let j : Sˣ →* Rˣ := Units.map (adjointFixedAlgebra α).val.toMonoidHom
    have hj (a : Sˣ) : α (j a).val = (j a).val := a.val.property
    have hjInv (a : Sˣ) : α ((j a)⁻¹ : Rˣ).val = ((j a)⁻¹ : Rˣ).val := by
      rw [← map_inv j]
      exact hj a⁻¹
    have htranslate (a : Sˣ) (z : S) :
        1 + (conjugationHomeomorph a z).val =
          (j a).val * (1 + z.val) * ((j a)⁻¹ : Rˣ).val := by
      change 1 + (j a).val * z.val * ((j a)⁻¹ : Rˣ).val = _
      rw [mul_add, mul_one, add_mul, Units.mul_inv]
    change r * (1 + (conjugationHomeomorph u x₀).val) =
      (1 + (conjugationHomeomorph v y₀).val) * α r at hr
    rw [htranslate, htranslate] at hr
    let t : R := ((j v)⁻¹ : Rˣ).val * r * (j u).val
    have ht : α t = t := by
      apply hintertwiner (1 + x₀) hx₀.1 (1 + y₀) hy₀.1 t
      have he := congrArg (fun w : R => ((j v)⁻¹ : Rˣ).val * w * (j u).val) hr
      change t * (1 + x₀.val) = (1 + y₀.val) * α t
      simpa only [t, map_mul, hj, hjInv, mul_assoc, Units.inv_mul_cancel_left,
        Units.inv_mul, mul_one] using he
    have he := congrArg (fun w : R => (j v).val * w * ((j u)⁻¹ : Rˣ).val) ht
    simpa only [t, map_mul, hj, hjInv, mul_assoc, Units.mul_inv_cancel_left,
      Units.mul_inv, mul_one] using he

end Langlands.BaseChange
