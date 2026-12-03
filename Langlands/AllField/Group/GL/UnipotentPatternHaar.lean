import Langlands.Group.GL.UpperUnipotentEntryCoordinates
import Langlands.Group.GL.LocalFieldTopology
import Langlands.AllField.HarmonicAnalysis.PadicScalarHaarScalingProof
import Langlands.HarmonicAnalysis.TriangularHaarModulus
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-! # Haar modulus for subgroups with prescribed upper-unitriangular entries -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace Langlands.GeneralLinear

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {r : ℕ}
  {H : Subgroup (GeneralLinear r F)} (hHU : H ≤ upperUnipotent r F)
  (p : Fin r × Fin r → Prop) [DecidablePred p]
  (hp : ∀ ij, p ij → ij.1 < ij.2)
  (hH : ∀ g : upperUnipotent r F, g.val ∈ H ↔
    ∀ ij : UpperEntryPair r, ¬p ij.val → g.val ij.val.1 ij.val.2 = 0)

/-- Extend an allowed set of entries by zero in all other strictly upper positions. -/
private def patternExtension (X : Subtype p → F) (ij : UpperEntryPair r) : F :=
  if h : p ij.val then X ⟨ij.val, h⟩ else 0

include hp in
/-- A subgroup with a prescribed zero pattern is homeomorphic to the space of its allowed
strictly upper entries. -/
def patternCoordinates : H ≃ₜ (Subtype p → F) where
  toFun g ij := g.val ij.val.1 ij.val.2
  invFun X := ⟨((upperEntryCoordinates r).symm (patternExtension p X)).val, by
    apply (hH _).mpr
    intro ij hij
    rw [← upperEntryCoordinates_apply, Homeomorph.apply_symm_apply]
    exact dite_eq_right hij⟩
  left_inv g := by
    have he : patternExtension p (fun ij => g.val ij.val.1 ij.val.2) =
        upperEntryCoordinates r (Subgroup.inclusion hHU g) := by
      funext ij
      rw [upperEntryCoordinates_apply]
      by_cases h : p ij.val
      · exact dite_eq_left h
      · rw [patternExtension, dite_eq_right h]
        exact ((hH (Subgroup.inclusion hHU g)).mp g.2 ij h).symm
    apply Subtype.ext
    change ((upperEntryCoordinates r).symm
      (patternExtension p (fun ij => g.val ij.val.1 ij.val.2))).val = g.val
    rw [he, Homeomorph.symm_apply_apply]
    rfl
  right_inv X := by
    funext ij
    change ((upperEntryCoordinates r).symm (patternExtension p X)).val ij.val.1 ij.val.2 = X ij
    rw [upperEntryCoordinates_symm_upper _ (hp ij.val ij.2)]
    exact dite_eq_left ij.2
  continuous_toFun := continuous_pi fun ij =>
    (continuous_apply ij.val.2).comp ((continuous_apply ij.val.1).comp
      ((Units.continuous_val : Continuous
        (fun g : GeneralLinear r F => (g.val : Matrix (Fin r) (Fin r) F))).comp
          continuous_subtype_val))
  continuous_invFun := by
    have he : Continuous (patternExtension (F := F) p) := by
      apply continuous_pi
      intro ij
      by_cases h : p ij.val
      · simpa only [patternExtension, dite_eq_left h] using
          (continuous_apply (⟨ij.val, h⟩ : Subtype p))
      · simpa only [patternExtension, dite_eq_right h] using
          (continuous_const : Continuous (fun _ : Subtype p → F => (0 : F)))
    exact (continuous_subtype_val.comp ((upperEntryCoordinates r).symm.continuous.comp he)).subtype_mk _

@[simp]
theorem patternCoordinates_apply (g : H) (ij : Subtype p) :
    patternCoordinates hHU p hp hH g ij = g.val ij.val.1 ij.val.2 :=
  rfl

private def patternGap (ij : Subtype p) : ℕ := ij.val.2.val - ij.val.1.val

private theorem patternTranslation_depends (g : H) (ij : Subtype p) (X Y : Subtype p → F)
    (heq : ∀ kl : Subtype p, patternGap p kl < patternGap p ij → X kl = Y kl) :
    patternCoordinates hHU p hp hH (g * (patternCoordinates hHU p hp hH).symm X) ij - X ij =
      patternCoordinates hHU p hp hH (g * (patternCoordinates hHU p hp hH).symm Y) ij - Y ij := by
  let e := patternCoordinates hHU p hp hH
  let j : UpperEntryPair r := ⟨ij.val, hp ij.val ij.2⟩
  let i := Subgroup.inclusion hHU
  have hsymm (Z : Subtype p → F) : i (e.symm Z) =
      (upperEntryCoordinates r).symm (patternExtension p Z) := rfl
  have hentry (b : H) : e b ij = upperEntryCoordinates r (i b) j :=
    (upperEntryCoordinates_apply (i b) j).symm
  change e (g * e.symm X) ij - X ij = e (g * e.symm Y) ij - Y ij
  rw [hentry, hentry]
  simp only [map_mul, hsymm, upperEntryCoordinates_mul, Homeomorph.apply_symm_apply,
    show patternExtension p X j = X ij from dite_eq_left ij.2,
    show patternExtension p Y j = Y ij from dite_eq_left ij.2]
  have hsum :
      (∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
        upperEntryCoordinates r (i g) ⟨(j.val.1, k), k.2.1⟩ *
          patternExtension p X ⟨(k, j.val.2), k.2.2⟩) =
      ∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
        upperEntryCoordinates r (i g) ⟨(j.val.1, k), k.2.1⟩ *
          patternExtension p Y ⟨(k, j.val.2), k.2.2⟩ := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : p (k.val, ij.val.2)
    · have hlt : patternGap p ⟨(k.val, ij.val.2), hk⟩ < patternGap p ij := by
        have ha : ij.val.1.val < k.val.val := k.2.1
        have hb : k.val.val < ij.val.2.val := k.2.2
        dsimp [patternGap]
        omega
      have hk' : p (k.val, j.val.2) := hk
      simp only [patternExtension, dite_eq_left hk']
      exact congrArg (fun x => upperEntryCoordinates r (i g) ⟨(j.val.1, k), k.2.1⟩ * x)
        (heq ⟨(k.val, ij.val.2), hk⟩ hlt)
    · simp [patternExtension, j, hk]
  rw [hsum]
  abel

section Modulus

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H]

include hHU hp hH in
/-- An automorphism acting entrywise by a diagonal conjugation has Haar modulus the
product of the absolute values of its allowed roots. -/
theorem pattern_mulEquivHaarChar (t : Fin r → Fˣ) (α : H ≃ₜ* H)
    (hα : ∀ (g : H) (ij : Subtype p), (α g).val ij.val.1 ij.val.2 =
      ((t ij.val.1 / t ij.val.2 : Fˣ) : F) * g.val ij.val.1 ij.val.2) :
    mulEquivHaarChar α = ∏ ij : Subtype p,
      ((LocalFieldData.ofInstances F).normalizedAbsUnits (t ij.val.1 / t ij.val.2) : ℝ≥0) := by
  let T := LocalFieldData.ofInstances F
  have : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let fieldMeas : MeasurableSpace F := borel F
  have fieldBorel : BorelSpace F := ⟨rfl⟩
  let E := Subtype p
  let key (ij : E) : ℕ ×ₗ (Fin r ×ₗ Fin r) := toLex (patternGap p ij, toLex ij.val)
  have hkey : Function.Injective key := fun i j h =>
    Subtype.ext (congrArg (fun z : ℕ ×ₗ (Fin r ×ₗ Fin r) => ofLex (ofLex z).2) h)
  let o : LinearOrder E := LinearOrder.lift' key hkey
  let order := @Fintype.orderIsoFinOfCardEq E o _ (Fintype.card E) rfl
  let a : Fin (Fintype.card E) ≃ E := order.toEquiv
  let reindex : (E → F) ≃ₜ (Fin (Fintype.card E) → F) :=
    { toFun := fun X i => X (a i)
      invFun := fun Z j => Z (a.symm j)
      left_inv := fun X => funext fun j => congrArg X (a.apply_symm_apply j)
      right_inv := fun Z => funext fun i => congrArg Z (a.symm_apply_apply i)
      continuous_toFun := continuous_pi fun i => continuous_apply (a i)
      continuous_invFun := continuous_pi fun j => continuous_apply (a.symm j) }
  let e := patternCoordinates hHU p hp hH
  let Φ := e.trans reindex
  let s (ij : E) := t ij.val.1 / t ij.val.2
  let ν : Measure F := addHaar
  have hν : ν.IsAddHaarMeasure := by
    dsimp [ν]
    infer_instance
  have htri : ∀ g : H, HarmonicAnalysis.IsTriangularShear (fun X => Φ (g * Φ.symm X)) := by
    intro g i X Y heq
    have hinv (Z : Fin (Fintype.card E) → F) : Φ.symm Z = e.symm (fun ij => Z (a.symm ij)) := rfl
    have hdep (j : E) (hj : patternGap p j < patternGap p (a i)) :
        X (a.symm j) = Y (a.symm j) := by
      apply heq
      apply (@OrderIso.lt_iff_lt (Fin (Fintype.card E)) E _ o.toPartialOrder.toPreorder
        order (a.symm j) i).mp
      change key (a (a.symm j)) < key (a i)
      rw [Equiv.apply_symm_apply]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hj)
    have hs := patternTranslation_depends hHU p hp hH
      g (a i) (fun j => X (a.symm j)) (fun j => Y (a.symm j)) hdep
    change e (g * Φ.symm X) (a i) - X i = e (g * Φ.symm Y) (a i) - Y i
    rw [hinv X, hinv Y]
    simpa only [Equiv.symm_apply_apply] using hs
  have hscale (i : Fin (Fintype.card E)) :
      (T.normalizedAbsUnits (s (a i)) : ℝ≥0) • ν.map (fun x => (s (a i) : F) * x) = ν := by
    rw [@AllField.HarmonicAnalysis.padicScalarHaarScaling F _ T fieldMeas fieldBorel ν hν
      (s (a i)), smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
  calc
    mulEquivHaarChar α = ∏ i : Fin (Fintype.card E), (T.normalizedAbsUnits (s (a i)) : ℝ≥0) :=
      HarmonicAnalysis.mulEquivHaarChar_eq_prod_of_triangular ν Φ htri α
        (fun i x => (s (a i) : F) * x) (fun _ => (continuous_const.mul continuous_id).measurable)
        (fun i => (T.normalizedAbsUnits (s (a i)) : ℝ≥0)) hscale (fun h i => hα h (a i))
    _ = _ := Fintype.prod_equiv a _ _ (fun _ => rfl)

end Modulus

end Langlands.GeneralLinear
