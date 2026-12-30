import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseComparison

/-! # Changing the circle orientation in a complex chart over the real ground field -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor.Archimedean _root_.MeasureTheory
open scoped NNReal _root_.Matrix ComplexConjugate

universe u v

namespace SplitRadical

/-- Entrywise complex conjugation on the rank one group. -/
def conjugateSL : SL2.G ℂ →ₜ* SL2.G ℂ where
  toMonoidHom := Matrix.SpecialLinearGroup.map (starRingEnd ℂ)
  continuous_toFun := by
    refine _root_.Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
    change Continuous fun g : SL2.G ℂ => conj (g.val i j)
    fun_prop

theorem conjugateSL_weyl : conjugateSL sl2Weyl = sl2Weyl := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change conj ((sl2Weyl : SL2.G ℂ).val i j) = _
  fin_cases i <;> fin_cases j <;> simp [sl2Weyl]

theorem conjugateSL_upper (z : ℂ) : conjugateSL (sl2Upper z) = sl2Upper (conj z) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change conj ((sl2Upper z).val i j) = _
  fin_cases i <;> fin_cases j <;> simp [sl2Upper]

private theorem diag_conj {x y : ℂˣ} (he : conj (x : ℂ) = (y : ℂ)) :
    conjugateSL (sl2Diag x) = sl2Diag y := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change conj ((sl2Diag x).val i j) = _
  fin_cases i <;> fin_cases j <;> simp [sl2Diag, he]

theorem conjugateSL_diag (x : ℂˣ) (hx : ‖(x : ℂ)‖ = 1) :
    conjugateSL (sl2Diag x) = sl2Diag x⁻¹ := by
  apply diag_conj
  rw [Units.val_inv_eq_inv_val]
  apply mul_right_cancel₀ x.ne_zero
  rw [inv_mul_cancel₀ x.ne_zero, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
  simp

private theorem conjugateSL_compact (k : SL2.G ℂ) (hk : k.valᴴ * k.val = 1) :
    (conjugateSL k).valᴴ * (conjugateSL k).val = 1 := by
  let f := starRingEnd ℂ
  have he : (conjugateSL k).valᴴ = f.mapMatrix k.valᴴ :=
    (Matrix.conjTranspose_map (conj : ℂ → ℂ) (fun _ => rfl)).symm
  rw [he]
  change f.mapMatrix k.valᴴ * f.mapMatrix k.val = 1
  rw [← map_mul, hk, map_one]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)

/-- Precompose a complex chart by entrywise conjugation. -/
def conjugated : SplitRadical (ι.comp conjugateSL) P where
  compact k h := p.compact _ (conjugateSL_compact k h)
  unipotent y := by
    change ι (conjugateSL (sl2Upper y)) ∈ _
    rw [conjugateSL_upper]
    exact p.unipotent _
  H := p.H
  diagonal t := by
    change ι (conjugateSL (sl2Diag (splitScale ℂ t))) = _
    rw [diag_conj (y := splitScale ℂ t) (Complex.conj_ofReal _), p.diagonal]
  positive := p.positive
  coord := Complex.conjLIE.toHomeomorph.trans p.coord
  coe_coord x := by
    change (p.coord (conj x) : G) = ι (conjugateSL (sl2Upper x))
    rw [p.coe_coord, conjugateSL_upper]

theorem conjugated_character (a : ℝˣ) :
    p.conjugated.character (complexScaledCharacter (realToComplex a)) =
      p.character (complexScaledCharacter (realToComplex a)) := by
  apply MonoidHom.ext
  intro n
  apply Units.ext
  let ψ := complexScaledCharacter (realToComplex a)
  let z := p.coord.symm n
  change ψ.complex (conj z) = ψ.complex z
  have e : Algebra.trace ℝ ℂ (((a : ℝ) : ℂ) * conj z) = Algebra.trace ℝ ℂ (((a : ℝ) : ℂ) * z) := by
    simpa [Complex.conjAe_coe] using Algebra.trace_eq_of_algEquiv Complex.conjAe (((a : ℝ) : ℂ) * z)
  dsimp only [ψ]
  rw [UnitaryAdditiveCharacter.complex_apply, UnitaryAdditiveCharacter.complex_apply,
    complexScaledCharacter_apply, complexScaledCharacter_apply]
  exact congrArg (fun x => (Real.fourierChar x : ℂ)) e

end SplitRadical

open SplitRadical

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {w : WeylLift S T} {i j : JacquetCell U} {g : PhaseCoordinate S.zeroLeviSubgroup} {H : S.splitPart}

set_option maxHeartbeats 1000000 in
/-- A trace character allows the opposite circle convention on the same oriented wall. -/
theorem PhaseChart.opposite (s : PhaseChart R χ w i j g H) {a : ℝˣ} (ha : g.Over a) :
    PhaseChart R χ w i j g.opposite H := by
  cases s with
  | @real P Q w ι j d' p hw r c hc hr h =>
    have e : (PhaseCoordinate.real (p.refinedDiagonal h.minimal hw) r c hc).opposite =
        .real (p.refinedDiagonal h.minimal hw) r c hc := by
      simp only [PhaseCoordinate.opposite]
      congr 1
      funext x hx
      have h1 : x⁻¹ = x := by
        apply Units.ext
        have hy : |(x : ℝ)| = 1 := hx
        rw [Units.val_inv_eq_inv_val]
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hy with hy|hy <;> simp [hy]
      apply Subtype.ext
      change (ι (sl2Diag x⁻¹) : G) = (ι (sl2Diag x) : G)
      rw [h1]
    rw [e]
    exact .real p hw r c hc hr h
  | @complex P Q w ι j d' p hw r c hc hr h =>
    change r = realToComplex a at ha
    subst r
    have hw' : ι.comp conjugateSL sl2Weyl = w.rep := by
      change ι (conjugateSL sl2Weyl) = _
      rw [conjugateSL_weyl,hw]
    have m : MinimalCells Q (p.conjugated.cell (complexScaledMeasure c hc)) j i
        (p.conjugated.character (complexScaledCharacter (realToComplex a))) χ := by
      refine ⟨h.minimal,⟨_,p.conjugated.genericCell _ _ h.minimal hw'⟩,h.outer,h.full,?_,?_⟩
      · change i.long = j.long * (ι (conjugateSL sl2Weyl) : G)
        rw [conjugateSL_weyl]
        exact h.long
      · rw [p.conjugated_character]
        exact h.character
    have e : (PhaseCoordinate.complex (p.refinedDiagonal h.minimal hw) (realToComplex a) c hc).opposite =
        .complex (p.conjugated.refinedDiagonal m.minimal hw') (realToComplex a) c hc := by
      simp only [PhaseCoordinate.opposite]
      congr 1
      funext x hx
      apply Subtype.ext
      change (ι (sl2Diag x⁻¹) : G) = (ι (conjugateSL (sl2Diag x)) : G)
      rw [conjugateSL_diag x hx]
    rw [e]
    exact .complex p.conjugated hw' _ c hc hr m

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
