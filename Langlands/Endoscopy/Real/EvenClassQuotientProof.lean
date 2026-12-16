import Langlands.Endoscopy.Real.EvenClassQuotientStatement
import Langlands.Endoscopy.Packet.CollapseProof
import Langlands.Endoscopy.Packet.EvenComparison

/-! # The central relation and character descent in class coordinates -/

namespace Langlands.Endoscopy.Real

open Packet

universe u

/-- The two possible kernel elements need not be distinct. -/
private theorem descends_iff_of_kernel {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (q : B →+ C) (hq : Function.Surjective q) (m : B)
    (hk : ∀ x, q x = 0 ↔ x = 0 ∨ x = m) (χ : AddChar B ℂ) :
    CharacterDescends q χ ↔ χ m = 1 := by
  constructor
  · rintro ⟨ψ, hψ⟩
    rw [hψ, (hk m).mpr (Or.inr rfl), ψ.map_zero_eq_one]
  intro hm
  have hfib : Function.FactorsThrough χ q := by
    intro x y hxy
    have h : χ (x - y) = 1 := by
      rcases (hk (x - y)).mp (by rw [map_sub, hxy, sub_self]) with he | he
      · rw [he, χ.map_zero_eq_one]
      · rw [he, hm]
    calc
      χ x = χ (x - y + y) := by rw [sub_add_cancel]
      _ = χ y := by rw [χ.map_add_eq_mul, h, one_mul]
  obtain ⟨f, he⟩ := (Function.factorsThrough_iff _).mp hfib
  have hf (x : B) : f (q x) = χ x := (congrFun he x).symm
  refine ⟨⟨f, ?_, ?_⟩, fun x => (hf x).symm⟩
  · rw [← map_zero q, hf, χ.map_zero_eq_one]
  · intro a b
    obtain ⟨x, rfl⟩ := hq a
    obtain ⟨y, rfl⟩ := hq b
    rw [← map_add, hf, hf, hf, χ.map_add_eq_mul]

/-- The central quotient kills precisely zero and the multiplicity parity vector
on both the full class space and its determinant kernel. -/
theorem evenClassQuotient : EvenClassQuotientStatement.{u} := by
  intro ι _ F hz
  obtain ⟨_, hk, E, hE, _, _⟩ := Packet.collapse F
  have hp : F.classParity ∈ LinearMap.ker F.classDet := by
    rw [LinearMap.mem_ker, ← F.collapse_z, F.classDet_collapse, hz]
  have hrel : F.relations ≤ F.centralRelations := le_sup_left
  let P : A F.Class →ₗ[ZMod 2] F.OEven hz := (Submodule.factor hrel).comp E.symm.toLinearMap
  have hsurj : Function.Surjective P := (Submodule.factor_surjective hrel).comp E.symm.surjective
  have hP (x : A ι) : P (F.collapse x) = F.centralRelations.mkQ x := by
    change Submodule.factor hrel (E.symm (F.collapse x)) = _
    rw [← hE, E.symm_apply_apply, Submodule.factor_mk]
  have hc : Function.Surjective F.collapse := by
    intro y
    obtain ⟨a, rfl⟩ := E.surjective y
    obtain ⟨x, rfl⟩ := F.relations.mkQ_surjective a
    exact ⟨x, (hE x).symm⟩
  have hd (y : A F.Class) : F.evenDet hz (P y) = F.classDet y := by
    obtain ⟨x, rfl⟩ := hc y
    rw [hP, F.classDet_collapse]
    rfl
  have hker (y : A F.Class) : P y = 0 ↔ y = 0 ∨ y = F.classParity := by
    constructor
    · obtain ⟨x, rfl⟩ := hc y
      rw [hP, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        GoodFamily.centralRelations, Submodule.mem_sup]
      rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
      rw [← hk, LinearMap.mem_ker] at ha
      rw [map_add, ha, zero_add, map_smul, F.collapse_z]
      have bits : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases bits t with rfl | rfl
      · exact Or.inl (zero_smul ..)
      · exact Or.inr (one_smul ..)
    · rintro (rfl | rfl)
      · exact map_zero P
      · rw [← F.collapse_z, hP, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  -- Restrict the comparison along the two determinant kernels.
  obtain ⟨D, hD⟩ := (Packet.evenComparison F hz).1
  let R : LinearMap.ker F.classDet →ₗ[ZMod 2] LinearMap.ker (F.evenDet hz) :=
    P.restrict (fun x hx => LinearMap.mem_ker.mpr ((hd x).trans hx))
  have hR : Function.Surjective R := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y.val
    have hx' : x ∈ LinearMap.ker F.classDet := by
      rw [LinearMap.mem_ker, ← hd, hx]
      exact y.property
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  let P₀ := D.symm.toLinearMap.comp R
  have hsurj₀ : Function.Surjective P₀ := D.symm.surjective.comp hR
  have hP₀ (x) : D (P₀ x) = R x := D.apply_symm_apply _
  have hker₀ (y) : P₀ y = 0 ↔ y = 0 ∨ y = ⟨F.classParity, hp⟩ := by
    rw [← D.injective.eq_iff, hP₀, map_zero, Subtype.ext_iff]
    change P y.val = 0 ↔ _
    simp only [hker, Subtype.ext_iff, Submodule.coe_zero]
  refine ⟨hp, P, P₀, hsurj, hsurj₀, hP, LinearMap.ext hd, ?_, hker, hker₀,
    descends_iff_of_kernel P.toAddMonoidHom hsurj _ hker,
    descends_iff_of_kernel P₀.toAddMonoidHom hsurj₀ _ hker₀⟩
  intro x
  rw [← hD, hP₀]
  rfl

end Langlands.Endoscopy.Real
