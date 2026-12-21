import Langlands.Endoscopy.SimultaneousTransfer.RegularBlock
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

open Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj

universe u w v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Z : LocalFamily.{u,w} F)

/-- A parametrization by a finite abelian group of rational classes and by
its dual of rows on the same locus. Only the relative factor formula is used. -/
structure CharacterRows where
  A : Type v
  [group : AddCommGroup A]
  [finite : Fintype A]
  row : AddChar A ℂ → Z.RowIndex
  same : ∀ χ, Z.fiber (row χ) = Z.fiber (row 0)
  column : ↥(Z.representatives (row 0)).reps ≃ A
  relative : ∀ (χ : AddChar A ℂ) (i k : ↥(Z.representatives (row 0)).reps),
    (Z.factor (row χ) i.val)⁻¹ * Z.factor (row χ) k.val =
      χ (column k - column i) * ((Z.factor (row 0) i.val)⁻¹ * Z.factor (row 0) k.val)

attribute [instance] CharacterRows.group CharacterRows.finite

namespace CharacterRows
variable {Z} (B : Z.CharacterRows.{u,w,v})

theorem nonzero (i : ↥(Z.representatives (B.row 0)).reps) :
    Z.factor (B.row 0) i.val ≠ 0 := by
  have h : i.val.val ∈ Z.fiber (B.row 0) := (Z.representatives (B.row 0)).classes.mem i
  unfold factor NormData.extend
  rw [dite_eq_left h]
  exact Units.ne_zero _

theorem injective : Function.Injective B.row := by
  intro χ ψ he
  apply AddChar.ext
  intro a
  let i := B.column.symm 0
  let k := B.column.symm a
  have h := B.relative χ i k
  rw [he, B.relative ψ i k] at h
  have hn := mul_ne_zero (inv_ne_zero (B.nonzero i)) (B.nonzero k)
  simpa only [i, k, Equiv.apply_symm_apply, sub_zero] using (mul_right_cancel₀ hn h).symm

def chosen := Finset.univ.map (⟨B.row, B.injective⟩ : AddChar B.A ℂ ↪ Z.RowIndex)

theorem mem (j : Z.RowIndex) : j ∈ B.chosen ↔ ∃ χ, B.row χ = j := by
  simp [chosen]

def enumerate : AddChar B.A ℂ ≃ ↥B.chosen :=
  Equiv.ofBijective (fun χ => ⟨B.row χ, (B.mem _).mpr ⟨χ, rfl⟩⟩) (by
    constructor
    · intro χ ψ h
      exact B.injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨χ, hχ⟩ := (B.mem j.val).mp j.property
      exact ⟨χ, Subtype.ext hχ⟩)

theorem separate (i k : ↥(Z.representatives (B.row 0)).reps) (h : i ≠ k) :
    ∃ (σ : Equiv.Perm ↥B.chosen) (a : ℂ), a ≠ 1 ∧ ∀ j : ↥B.chosen,
      (Z.factor (σ j).val i.val)⁻¹ * Z.factor (σ j).val k.val =
        a * ((Z.factor j.val i.val)⁻¹ * Z.factor j.val k.val) := by
  have hd : B.column k - B.column i ≠ 0 :=
    sub_ne_zero.mpr (B.column.injective.ne (Ne.symm h))
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr hd
  let σ := (B.enumerate.symm.trans (Equiv.addLeft χ)).trans B.enumerate
  refine ⟨σ, _, hχ, fun j => ?_⟩
  obtain ⟨ψ, rfl⟩ := B.enumerate.surjective j
  have hσ : σ (B.enumerate ψ) = B.enumerate (χ + ψ) := by simp [σ]
  rw [hσ]
  change (Z.factor (B.row (χ + ψ)) i.val)⁻¹ * Z.factor (B.row (χ + ψ)) k.val =
    χ (B.column k - B.column i) * ((Z.factor (B.row ψ) i.val)⁻¹ * Z.factor (B.row ψ) k.val)
  rw [B.relative, B.relative ψ, AddChar.add_apply, mul_assoc]

/-- Numerical inversion block with the actual transfer factors and measures. -/
def block : Z.RegularBlock where
  base := B.row 0
  chosen := B.chosen
  mem := (B.mem _).mpr ⟨0, rfl⟩
  same j hj := by
    obtain ⟨χ, rfl⟩ := (B.mem j).mp hj
    exact B.same χ
  size := by
    have h := (Fintype.card_congr B.column).trans
      (AddChar.card_eq.symm.trans (Fintype.card_congr B.enumerate))
    simpa using h
  separate := B.separate

end CharacterRows

theorem blocks_of_characterRows (h : ∀ p ∈ Z.essential,
    ∃ B : Z.CharacterRows.{u,w,v}, p.val ∈ Z.fiber (B.row 0)) : Z.Blocks := by
  intro p hp
  obtain ⟨B, hB⟩ := h p hp
  exact ⟨B.block, hB⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
