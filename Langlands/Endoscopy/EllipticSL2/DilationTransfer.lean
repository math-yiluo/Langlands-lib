import Langlands.Endoscopy.EllipticSL2.NonarchimedeanTransfer

/-! # Diagonal conjugation on elliptic orbital sums and transfer -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup

section Normed

variable {F : Type} [NontriviallyNormedField F] {d : F} [Fact (¬ IsSquare d)]
  {u : Fˣ} {z : Torus d}

/-- Pullback on group tests by conjugation by `diag(a,1)`. -/
def dilateTest (a : Fˣ) : Module.End ℂ (SchwartzBruhat (SL(2, F))) where
  toFun f := ⟨f ∘ dilate a, f.locallyConstant.comp_continuous (dilate_continuous a),
    f.hasCompactSupport.comp_homeomorph (dilateEquiv a).toHomeomorph⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dilateTest_apply (a : Fˣ) (f : SchwartzBruhat (SL(2, F))) (δ : SL(2, F)) :
    dilateTest a f δ = f (dilate a δ) := rfl

theorem classSign_dilate (hl : LocalClasses d) (z : Torus d) (a : Fˣ) (δ : SL(2, F)) :
    classSign z (dilate a δ) = normWeight d (a : F) * classSign z δ := by
  rw [classSign_eq, classSign_eq, ← normWeight_mul hl, ← mul_div_assoc]
  rfl

theorem isConj_dilate_orbitRep (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hz : z.val.val.im ≠ 0) (a : Fˣ) (i j : Bool)
    (h : normWeight d (a : F) * (if i then -1 else 1) = if j then -1 else 1) :
    IsConj (dilate a (orbitRep z u i)) (orbitRep z u j) := by
  have ht : (dilate a (orbitRep z u i)).val.trace = (orbitRep z u i).val.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    rfl
  apply ((hl.2 z hz).2.1 ⟨_,ht.trans (orbitRep_trace z u i)⟩ ⟨_,orbitRep_trace z u j⟩).mp
  change classSign z (dilate a (orbitRep z u i)) = classSign z (orbitRep z u j)
  rw [classSign_dilate hl, orbitRep_sign hl hz hu, orbitRep_sign hl hz hu, h]

variable [ProperSpace F] [CharZero F] [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure]

/-- The sum of the two group integrals over an elliptic trace fibre, before dividing by
centralizer mass. -/
def ellipticSum (u : Fˣ) (z : Torus d) (f : SL(2, F) → ℂ) : ℂ :=
  groupOrbit μ f (orbitRep z u false) + groupOrbit μ f (orbitRep z u true)

theorem groupOrbit_dilate_pair (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hz : z.val.val.im ≠ 0) (a : Fˣ) (f : SL(2, F) → ℂ) :
    (normWeight d (a : F) = 1 ∧ ∀ i, groupOrbit μ (f ∘ dilate a) (orbitRep z u i) =
      groupOrbit μ f (orbitRep z u i)) ∨
    (normWeight d (a : F) = -1 ∧ ∀ i, groupOrbit μ (f ∘ dilate a) (orbitRep z u i) =
      groupOrbit μ f (orbitRep z u (!i))) := by
  rcases sq_eq_one_iff.mp (normWeight_sq (d := d) a.ne_zero) with h|h
  · left
    refine ⟨h, fun i => ?_⟩
    rw [groupOrbit_dilate]
    exact groupOrbit_isConj μ f (isConj_dilate_orbitRep hl hu hz a i i (by rw [h, one_mul]))
  · right
    refine ⟨h, fun i => ?_⟩
    rw [groupOrbit_dilate]
    exact groupOrbit_isConj μ f (isConj_dilate_orbitRep hl hu hz a i (!i) (by cases i <;> simp [h]))

theorem ellipticSum_dilate (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hz : z.val.val.im ≠ 0) (a : Fˣ) (f : SL(2, F) → ℂ) :
    ellipticSum μ u z (f ∘ dilate a) = ellipticSum μ u z f := by
  unfold ellipticSum
  rcases groupOrbit_dilate_pair μ hl hu hz a f with ⟨_,h⟩|⟨_,h⟩
  · rw [h, h]
  · rw [h, h, add_comm]
    rfl

variable [MeasurableSpace (Torus d)] (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ)

theorem regularTransfer_dilate (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (v : AbsoluteValue F ℝ) (a : Fˣ) (f : SL(2, F) → ℂ) (z : Torus d) :
    regularTransfer μ dt (f ∘ dilate a) v L t u z =
      normWeight d (a : F) * regularTransfer μ dt f v L t u z := by
  by_cases hz : z.val.val.im ≠ 0
  · rw [regularTransfer_expand μ dt L t hl hu hz, regularTransfer_expand μ dt L t hl hu hz]
    rcases groupOrbit_dilate_pair μ hl hu hz a f with ⟨ha,h⟩|⟨ha,h⟩
    · rw [h, h, ha, one_mul]
    · rw [h, h, ha]
      simp only [Bool.not_false, Bool.not_true]
      ring
  · simp [regularTransfer, hz]

end Normed

attribute [local instance] LocalGalois.localNormedField

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (d e : F) [Fact (¬ IsSquare d)] [Fact (¬ IsSquare e)]

theorem exists_normWeight_ne (h : ¬ IsSquare (d * e)) :
    ∃ a : Fˣ, normWeight d (a : F) ≠ normWeight e (a : F) := by
  have hd : d ≠ 0 := fun h => (Fact.out : ¬ IsSquare d) (h.symm ▸ IsSquare.zero)
  have he : e ≠ 0 := fun h => (Fact.out : ¬ IsSquare e) (h.symm ▸ IsSquare.zero)
  obtain ⟨a,ha⟩ := exists_hilbertSymbol_eq_neg_one (F := F)
    (a := Units.mk0 d hd * Units.mk0 e he) h
  rw [hilbertSymbol_mul_left] at ha
  have hh : normWeight d (a : F) * normWeight e (a : F) = -1 := by
    rw [normWeight_unit, normWeight_unit, (localStatement.1 F d).2 hd,
      (localStatement.1 F e).2 he, ← Int.cast_mul, ← Units.val_mul, ha]
    norm_num
  refine ⟨a,fun heq => ?_⟩
  rw [heq, ← sq, normWeight_sq a.ne_zero] at hh
  norm_num at hh

variable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ)

theorem nonarchimedeanTransfer_dilate (a : Fˣ) (f : SchwartzBruhat (SL(2, F))) :
    nonarchimedeanTransfer d μ dt L t (dilateTest a f) =
      normWeight d (a : F) • nonarchimedeanTransfer d μ dt L t f := by
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let T := nonarchimedeanTransfer d μ dt L t
  have hl := (localStatement.1 F d).1
  obtain ⟨u,hu⟩ := exists_nonNorm hl
  apply Subtype.ext
  refine eq_of_eqOn_regular (T (dilateTest a f)).continuous (normWeight d (a : F) • T f).continuous
    fun z hz => ?_
  change T (dilateTest a f) z = normWeight d (a : F) * T f z
  unfold T
  rw [nonarchimedeanTransfer_apply μ dt L t hu _ hz, nonarchimedeanTransfer_apply μ dt L t hu _ hz]
  exact regularTransfer_dilate μ dt L t hl hu _ a f z

end Langlands.Endoscopy.EllipticSL2
