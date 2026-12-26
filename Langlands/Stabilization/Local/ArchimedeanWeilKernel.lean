import Langlands.Stabilization.Local.ArchimedeanWeilGlue
import Langlands.Stabilization.Local.ArchimedeanRetraction
import Langlands.Stabilization.Local.RealInversionPlace

/-! # Complex coordinates for the local Weil kernel -/

noncomputable section
namespace Langlands.Stabilization.Local.ArchimedeanWeil

open NumberField ClassFieldTheory.Global Langlands.Global Langlands.Global.AdelicFunctoriality
open RealInversion ArchimedeanRetraction RelativeWeilGroup
open scoped NumberField

universe u

variable {c : FundamentalClass.ClassFamily.{u}} {F E : Type u}
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]

omit [NumberField E] in
/-- Transport from the completion coordinates to those of the Weil map.
The change of coordinates is either the identity or complex conjugation. -/
private theorem coordinates {w : NumberField.InfinitePlace E} (hw : w.IsComplex)
    (ψw : w.Completion →+* ℂ) (hc : Continuous ψw) :
    ∃ t : ℂˣ →ₜ* ℂˣ, (∀ z, t z = Units.map ψw.toMonoidHom (complexUnit hw z)) ∧
      (∀ z, t (t z) = z) ∧ ∀ z, t (conjugate z) = conjugate (t z) := by
  let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm
  let f := ψw.comp e.toRingHom
  have hf : Continuous f := hc.comp
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous
  let t : ℂˣ →ₜ* ℂˣ := {
    toMonoidHom := Units.map f.toMonoidHom
    continuous_toFun := hf.units_map _ }
  refine ⟨t, fun _ => rfl, ?_, ?_⟩
  · intro z
    apply Units.ext
    change f (f z.val) = z.val
    rcases Complex.ringHom_eq_id_or_conj_of_continuous hf with h | h <;> simp [h]
  · intro z
    apply Units.ext
    change f (star z.val) = star (f z.val)
    rcases Complex.ringHom_eq_id_or_conj_of_continuous hf with h | h <;> simp [h]

/-- Correct the coordinates and the inversion in the local reciprocity map,
retaining every equivariance relation for the conjugation action. -/
theorem kernel {w : NumberField.InfinitePlace E} (hw : w.IsComplex)
    (ψw : w.Completion →+* ℂ) (hc : Continuous ψw)
    (k : ℂˣ → RelativeWeilGroup c F E)
    (hk : ∀ x : w.Completionˣ, k (Units.map ψw.toMonoidHom x) =
      (inclusion c F E (IdeleClassGroup.ofCompletion (𝓞 E) E w x))⁻¹)
    (R : IdeleClasses E →ₜ* ℂˣ) (hR : Retracts hw R) :
    ∃ r : IdeleClasses E →ₜ* ℂˣ, (∀ a z, inclusion c F E a = k z → r a = z) ∧
      ∀ a d, R d = conjugate (R a) → r d = star (r a) := by
  obtain ⟨t, ht, tinv, tconj⟩ := coordinates hw ψw hc
  let r := (t.comp R)⁻¹
  refine ⟨r, ?_, ?_⟩
  · intro a z ha
    have he (y : ℂˣ) : k (t y) = inclusion c F E ((atComplex hw y)⁻¹) := by
      rw [ht, hk, map_inv]
      rfl
    have h : a = (atComplex hw (t z))⁻¹ := by
      apply inclusion_injective c F E
      rw [ha, ← he, tinv]
    change (t (R a))⁻¹ = z
    rw [h, map_inv, hR.1, map_inv, tinv, inv_inv]
  · intro a d hd
    change (t (R d))⁻¹ = conjugate (t (R a))⁻¹
    rw [hd, tconj, map_inv]

theorem projection_inclusion (c : FundamentalClass.ClassFamily.{u}) (F : Type u)
    [Field F] [NumberField F] [Algebra F E] [IsGalois F E] (a : IdeleClasses E) :
    projection c F E (inclusion c F E a) = 1 := by
  rw [← MonoidHom.mem_ker, ← RelativeWeilGroup.exact]
  exact ⟨a, rfl⟩

end Langlands.Stabilization.Local.ArchimedeanWeil
