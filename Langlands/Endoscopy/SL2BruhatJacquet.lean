import Langlands.Endoscopy.SL2Model
import Langlands.Representation.Jacquet.Coinvariants

/-! # The Jacquet module of an SL₂ principal series along the upper Borel -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.GroupScheme.SplitExistence

namespace Langlands.Endoscopy.SL2

universe u v

variable {F : Type u} [Field F]

/-- The unipotent radical `N` of the upper Borel subgroup: the matrices of
`B` whose first diagonal entry is one. -/
def unipotent (F : Type u) [Field F] : Subgroup (G F) :=
  (first F).ker.map (B F).subtype

/-- The upper Borel subgroup normalizes its unipotent radical. -/
theorem borel_le_normalizer : B F ≤ Subgroup.normalizer (unipotent F : Set (G F)) := by
  have h := Subgroup.le_normalizer_map (H := (first F).ker) (B F).subtype
  rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h
  exact h

theorem sl2Upper_mem_unipotent (x : F) : sl2Upper x ∈ unipotent F :=
  ⟨upper 1 x, by simp, by
    apply Subtype.ext
    change ((sl2Diag 1 * sl2Upper x : G F) : Matrix (Fin 2) (Fin 2) F) = _
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2Diag, sl2Upper, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The descended action of the upper Borel subgroup on the unnormalized
Jacquet module `V_N`, the `N`-coinvariants. -/
def borelAction {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (G F) V) :
    Representation ℂ (B F) (Jacquet.Coinvariants ρ (unipotent F)) :=
  Jacquet.action ρ (unipotent F) (B F) borel_le_normalizer

/-- The Jacquet module of the normalized principal series `I(χ|·|^s)` along
the upper Borel is two-dimensional, with the two terms of the Bruhat
filtration. Evaluation at the identity descends to a functional `ev` on
`V_N`, on which `diag(a, a⁻¹)` acts by `χ(a)|a|^{s+1}`; on its kernel,
the image of the sections supported on the open cell, it acts by
`χ⁻¹(a)|a|^{1-s}`. -/
def BruhatJacquetStatement (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] : Prop :=
  ∀ (χ : Quasicharacter F) (s : ℂ),
    FiniteDimensional ℂ (Jacquet.Coinvariants (principalSeries χ s) (unipotent F)) ∧
    Module.finrank ℂ (Jacquet.Coinvariants (principalSeries χ s) (unipotent F)) = 2 ∧
    ∃ ev : Jacquet.Coinvariants (principalSeries χ s) (unipotent F) →ₗ[ℂ] ℂ,
      (∀ f : Sections χ s,
        ev (Jacquet.mk (principalSeries χ s) (unipotent F) f) = sectionValue f 1) ∧
      (∀ (a : Fˣ) x, ev (borelAction (principalSeries χ s) (upper a 0) x) =
        (χ a : ℂ) * TateRecovery.absPower a (s + 1) * ev x) ∧
      ∀ (a : Fˣ) x, ev x = 0 → borelAction (principalSeries χ s) (upper a 0) x =
        ((χ a⁻¹ : ℂ) * TateRecovery.absPower a (1 - s)) • x

end Langlands.Endoscopy.SL2
