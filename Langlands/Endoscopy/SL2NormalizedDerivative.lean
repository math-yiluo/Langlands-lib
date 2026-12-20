import Langlands.Endoscopy.SL2QuadraticSplit
import Langlands.Representation.Clifford.CoinductionIsotypic
import Langlands.Representation.Jacquet.SmoothTwist
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # The normalized Jacquet character of complementary summands on SL₂ -/

noncomputable section

open Langlands.HarmonicAnalysis
open scoped NNReal ValuativeRel

namespace Langlands.Endoscopy.SL2

universe u v

variable {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

section Evaluation

variable {χ : Quasicharacter F} {s : ℂ} {V W : Subrepresentation (principalSeries χ s)}

/-- Right translations detect a nonzero section by its value at the identity. -/
theorem exists_section_one_ne_zero (hV : V ≠ ⊥) :
    ∃ f ∈ V, sectionValue f 1 ≠ 0 := by
  have hn : V.toSubmodule ≠ ⊥ := fun h => hV (Subrepresentation.toSubmodule_injective h)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  by_contra! h
  apply hf0
  apply Subtype.ext
  apply Subtype.ext
  funext g
  have he := h (principalSeries χ s g f) (V.apply_mem_toSubmodule g hf)
  change sectionValue f (1 * g) = 0 at he
  rw [one_mul] at he
  exact he

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem line_of_functional {X : Type v} [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ (G F) X} {V W : Subrepresentation ρ} (h : IsCompl V W)
    [FiniteDimensional ℂ (Jacquet.Coinvariants ρ (unipotent F))]
    (hd2 : Module.finrank ℂ (Jacquet.Coinvariants ρ (unipotent F)) = 2)
    (ev : Jacquet.Coinvariants ρ (unipotent F) →ₗ[ℂ] ℂ) (e : Fˣ → ℂ)
    (hcov : ∀ a x, ev (borelAction ρ (upper a 0) x) = e a * ev x)
    (hV : ∃ v ∈ V, ev (Jacquet.mk ρ (unipotent F) v) ≠ 0)
    (hW : ∃ w ∈ W, ev (Jacquet.mk ρ (unipotent F) w) ≠ 0) :
    JacquetLine V.toRepresentation e := by
  let p := Clifford.projOfIsCompl h
  let P := (Jacquet.map (unipotent F) (B F) borel_le_normalizer p).toLinearMap
  have hs : Function.Surjective P := by
    intro x
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective V.toRepresentation (unipotent F) x
    refine ⟨Jacquet.mk ρ (unipotent F) v.val, ?_⟩
    change Jacquet.mk V.toRepresentation (unipotent F) (Clifford.projOfIsCompl h v.val) = _
    rw [Clifford.projOfIsCompl_apply_of_mem h v.property]
  have hn : ¬Function.Injective P := by
    obtain ⟨w, hw, hw0⟩ := hW
    have hp : p w = 0 := Submodule.projectionOnto_apply_of_mem_right
      (FiniteIndexSemisimplicity.isCompl_toSubmodule h) hw
    intro hi
    apply hw0
    rw [show Jacquet.mk ρ (unipotent F) w = 0 from hi (by
      rw [map_zero]
      change Jacquet.mk V.toRepresentation (unipotent F) (p w) = 0
      rw [hp, map_zero]), map_zero]
  have := FiniteDimensional.of_surjective P hs
  let i : V.toRepresentation.IntertwiningMap ρ :=
    ⟨V.toSubmodule.subtype, fun _ => rfl⟩
  let J := Jacquet.map (unipotent F) (B F) borel_le_normalizer i
  let E := ev.comp J.toLinearMap
  have hE : Function.Surjective E := by
    obtain ⟨v, hv, hv0⟩ := hV
    let x := Jacquet.mk V.toRepresentation (unipotent F) ⟨v,hv⟩
    have he : E x ≠ 0 := hv0
    intro z
    refine ⟨(z / E x) • x, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ he]
  have hdim : Module.finrank ℂ (Jacquet.Coinvariants V.toRepresentation (unipotent F)) = 1 := by
    have hu := LinearMap.finrank_le_finrank_of_surjective hs
    have hl := LinearMap.finrank_le_finrank_of_surjective hE
    rw [Module.finrank_self] at hl
    have hne : Module.finrank ℂ (Jacquet.Coinvariants ρ (unipotent F)) ≠
        Module.finrank ℂ (Jacquet.Coinvariants V.toRepresentation (unipotent F)) :=
      fun e => hn ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr hs)
    omega
  refine ⟨inferInstance, hdim, ?_⟩
  intro a x
  have hI := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hdim.trans (Module.finrank_self ℂ).symm)).mpr hE
  apply hI
  rw [map_smul, smul_eq_mul]
  change ev (J (Jacquet.action V.toRepresentation (unipotent F) (B F) borel_le_normalizer
    (upper a 0) x)) = e a * ev (J x)
  rw [J.isIntertwining]
  exact hcov a (J x)

/-- A split into two nonzero subrepresentations forces one Jacquet line on each
side. Only the dimension and evaluation clauses of the Bruhat calculation enter. -/
theorem jacquetLine_of_isCompl (hB : BruhatJacquetStatement F)
    (h : IsCompl V W) (hV : V ≠ ⊥) (hW : W ≠ ⊥) :
    JacquetLine V.toRepresentation (fun a => (χ a : ℂ) * TateRecovery.absPower a (s + 1)) := by
  obtain ⟨hd, hd2, ev, hev, hcov, _⟩ := hB χ s
  refine line_of_functional h hd2 ev _ hcov ?_ ?_
  · simpa only [hev] using exists_section_one_ne_zero hV
  · simpa only [hev] using exists_section_one_ne_zero hW

end Evaluation

section Normalization

variable {X : Type v} [AddCommGroup X] [Module ℂ X]

/-- Normalize the Borel action on the coinvariants by the inverse of the
character used in the definition of the normalized principal series. -/
def normalizedJacquetAction (ρ : Representation ℂ (G F) X) :
    Representation ℂ (B F) (Jacquet.Coinvariants ρ (unipotent F)) :=
  Jacquet.characterTwistedAction ρ (unipotent F) (B F) borel_le_normalizer
    (halfModulus F).toMonoidHom⁻¹

/-- The simultaneous ordinary weight space for the normalized diagonal action. -/
def normalizedWeight (ρ : Representation ℂ (G F) X) (χ : Quasicharacter F) :
    Submodule ℂ (Jacquet.Coinvariants ρ (unipotent F)) :=
  ⨅ a : Fˣ, Module.End.eigenspace (normalizedJacquetAction ρ (upper a 0)) (χ a : ℂ)

theorem halfModulus_upper_zero (a : Fˣ) :
    ((halfModulus F).toMonoidHom (upper a 0) : ℂ) = TateRecovery.absPower a 1 := by
  change (Jacquet.complexCharacter (Plancherel.fieldNormUnits F) (first F (upper a 0)) : ℂ) = _
  rw [first_upper, Jacquet.complexCharacter_apply]
  let r : ℝ≥0 := Plancherel.fieldNormUnits F a
  have hr : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (Plancherel.fieldNormUnits F a).ne_zero
  change ((r : ℝ) : ℂ) = Complex.exp (1 * (Real.log (r : ℝ) : ℂ))
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (lt_of_le_of_ne r.coe_nonneg hr.symm)]

theorem normalizedWeight_eq_top {ρ : Representation ℂ (G F) X} {χ : Quasicharacter F}
    (h : ∀ a x, borelAction ρ (upper a 0) x = ((χ a : ℂ) * TateRecovery.absPower a 1) • x) :
    normalizedWeight ρ χ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine (Submodule.mem_iInf _).mpr fun a => Module.End.mem_eigenspace_iff.mpr ?_
  change (((halfModulus F).toMonoidHom⁻¹ (upper a 0)) : ℂ) •
    borelAction ρ (upper a 0) x = (χ a : ℂ) • x
  rw [h, ← halfModulus_upper_zero, smul_smul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    mul_comm (χ a : ℂ), inv_mul_cancel_left₀ _]
  exact Units.ne_zero _

omit [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem scalar_of_isCompl {ρ : Representation ℂ (G F) X} {V W : Subrepresentation ρ}
    (h : IsCompl V W) {e : Fˣ → ℂ}
    (hv : JacquetLine V.toRepresentation e) (hw : JacquetLine W.toRepresentation e) :
    ∀ a x, borelAction ρ (upper a 0) x = e a • x := by
  intro a x
  have aux (Y : Subrepresentation ρ) (hy : JacquetLine Y.toRepresentation e)
      (y : X) (hmem : y ∈ Y.toSubmodule) :
      borelAction ρ (upper a 0) (Jacquet.mk ρ (unipotent F) y) =
        e a • Jacquet.mk ρ (unipotent F) y := by
    let i : Y.toRepresentation.IntertwiningMap ρ := ⟨Y.toSubmodule.subtype, fun _ => rfl⟩
    let J := Jacquet.map (unipotent F) (B F) borel_le_normalizer i
    let z := Jacquet.mk Y.toRepresentation (unipotent F) ⟨y,hmem⟩
    calc
      _ = J (borelAction Y.toRepresentation (upper a 0) z) :=
        (Representation.IntertwiningMap.isIntertwining _ _ J (upper a 0) z).symm
      _ = _ := by rw [hy.2.2, map_smul]; rfl
  obtain ⟨u, rfl⟩ := Jacquet.mk_surjective ρ (unipotent F) x
  have hu : u ∈ V.toSubmodule ⊔ W.toSubmodule := by
    rw [(FiniteIndexSemisimplicity.isCompl_toSubmodule h).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨v, hV, w, hW, rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add, map_add, aux V hv v hV, aux W hw w hW, smul_add]

private theorem weight_count {ρ : Representation ℂ (G F) X} {χ : Quasicharacter F} {n : ℕ}
    (h : ∀ a x, borelAction ρ (upper a 0) x = ((χ a : ℂ) * TateRecovery.absPower a 1) • x)
    (hd : Module.finrank ℂ (Jacquet.Coinvariants ρ (unipotent F)) = n) :
    normalizedWeight ρ χ = ⊤ ∧ Module.finrank ℂ (normalizedWeight ρ χ) = n := by
  have ht := normalizedWeight_eq_top h
  exact ⟨ht, by rw [ht, finrank_top, hd]⟩

/-- In any nontrivial splitting at exponent zero the ordinary normalized
χ-weight spaces exhaust the three Jacquet modules and have dimensions 2, 1, 1. -/
theorem normalizedWeight_of_isCompl {χ : Quasicharacter F}
    {V W : Subrepresentation (principalSeries χ 0)} (hB : BruhatJacquetStatement F)
    (h : IsCompl V W) (hV : V ≠ ⊥) (hW : W ≠ ⊥) :
    (normalizedWeight (principalSeries χ 0) χ = ⊤ ∧
      Module.finrank ℂ (normalizedWeight (principalSeries χ 0) χ) = 2) ∧
    (normalizedWeight V.toRepresentation χ = ⊤ ∧
      Module.finrank ℂ (normalizedWeight V.toRepresentation χ) = 1) ∧
    (normalizedWeight W.toRepresentation χ = ⊤ ∧
      Module.finrank ℂ (normalizedWeight W.toRepresentation χ) = 1) := by
  have hv := jacquetLine_of_isCompl hB h hV hW
  have hw := jacquetLine_of_isCompl hB h.symm hW hV
  rw [zero_add] at hv hw
  exact ⟨weight_count (scalar_of_isCompl h hv hw) (hB χ 0).2.1,
    weight_count hv.2.2 hv.2.1, weight_count hw.2.2 hw.2.1⟩

end Normalization

end Langlands.Endoscopy.SL2
