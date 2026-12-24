import Langlands.Endoscopy.LieGlobal.PhaseSeparation
import Langlands.Endoscopy.LieGlobal.AdelicPhaseProof

/-! # Separating a quadratic phase integral on adelic rows -/

noncomputable section
open NumberField MeasureTheory
open scoped Matrix FourierTransform Classical

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
open Automorphic.CuspidalWhittaker HarmonicAnalysis

universe u
namespace PhaseSeparation

variable {k : Type u} [Field k] [NumberField k] {n : ℕ}

local instance : MeasurableSpace (RowVector k n) := borel _
local instance : MeasurableSpace (FiniteAdeles k) := borel _
local instance : BorelSpace (FiniteAdeles k) := ⟨rfl⟩
local instance : SecondCountableTopology (FiniteAdeles k) := finiteAdeles_secondCountableTopology k
local instance : LocallyCompactSpace (FiniteAdeles k) := finiteAdeles_locallyCompactSpace k

variable (B : RationalGL k n) (ψ : AddChar (Adeles k) ℂ) (b : k)
  (hb : ∀ x, ψ x = standardCharacter k (algebraMap k (Adeles k) b * x))

include hb in
/-- One calculation covers both the Fourier kernel and the half phase. -/
theorem split_character (t : k) (x y : RowVector k n) :
    ψ (algebraMap k (Adeles k) t * ∑ j, y 0 j * (x * (AdelicGL.rational k n B).val) 0 j) =
      archGramCharacter B b t (archimedeanCoordinates k n x) (archimedeanCoordinates k n y) *
      finiteGramCharacter B ψ t (finiteCoordinates k n x) (finiteCoordinates k n y) := by
  rw [addChar_eq_infinite_mul_finite, hb, standardCharacter_mul_infiniteAdele]
  unfold archGramCharacter finiteGramCharacter finiteCharacter gramValue
  congr 1
  · simp only [adeles_mul_fst, adeles_algebraMap_fst, adeles_sum_fst, map_mul, map_sum,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, Matrix.mul_apply,
      AdelicGL.rational_apply, archimedeanCoordinates]
  · simp only [adeles_mul_snd, adeles_algebraMap_snd, adeles_sum_snd, Matrix.mul_apply,
      AdelicGL.rational_apply, finiteCoordinates]

variable [CompactSpace (AdeleQuotient k)]

private theorem tensor (g : ArchRow k n → ℂ) (h : FinRow k n → ℂ) :
    (∫ x, g (archimedeanCoordinates k n x) * h (finiteCoordinates k n x)
        ∂rectangleMeasure k 1 n) =
      ((rowConstant k n : ℝ) : ℂ) *
        ((∫ u, g u) * ∫ v, h v ∂(Measure.addHaar : Measure (FinRow k n))) := by
  rw [integral_rect_tensor, Complex.real_smul]

include hb in
theorem split_fourier (g : ArchRow k n → ℂ) (h : FinRow k n → ℂ) (x : RowVector k n) :
    gramFourier B ψ (fun y => g (archimedeanCoordinates k n y) * h (finiteCoordinates k n y)) x =
      ((rowConstant k n : ℝ) : ℂ) *
        (bicharacterFourier volume (archGramCharacter B b 1) g (archimedeanCoordinates k n x) *
          bicharacterFourier Measure.addHaar (finiteGramCharacter B ψ 1) h
            (finiteCoordinates k n x)) := by
  unfold gramFourier Global.RankinSelbergGlobal.fourierTransform bicharacterFourier
  rw [← tensor (fun u => archGramCharacter B b 1 (archimedeanCoordinates k n x) u * g u)
    (fun v => finiteGramCharacter B ψ 1 (finiteCoordinates k n x) v * h v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have he := split_character B ψ b hb 1 x y
  rw [map_one, one_mul] at he
  rw [he]
  ring

include hb in
theorem split_integrals (g : SchwartzMap (ArchRow k n) ℂ) (h : FinRow k n → ℂ)
    (hl : IsLocallyConstant h) (hc : HasCompactSupport h) (hB : B.valᵀ = B.val)
    (hψ : IsStandardAdditiveCharacter k ψ) :
    let μ := (Measure.addHaar : Measure (FinRow k n))
    let A := archGramCharacter B b
    let D := finiteGramCharacter B ψ
    ((rowConstant k n : ℝ) : ℂ) * (phaseResponse volume A g * phaseResponse μ D h) =
      inversePhaseIntegral volume A g * inversePhaseIntegral μ D h := by
  intro μ A D
  let f := fun x => g (archimedeanCoordinates k n x) * h (finiteCoordinates k n x)
  have hf : f ∈ schwartzBruhat k n :=
    Submodule.subset_span (show IsPureSchwartzBruhat k n f from ⟨g, h, hl, hc, rfl⟩)
  let c := ((rowConstant k n : ℝ) : ℂ)
  have hcn : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast rowConstant_ne_zero k n)
  have hq (x : RowVector k n) : halfPhase B ψ x =
      A (2 : k)⁻¹ (archimedeanCoordinates k n x) (archimedeanCoordinates k n x) *
      D (2 : k)⁻¹ (finiteCoordinates k n x) (finiteCoordinates k n x) :=
    split_character B ψ b hb (2 : k)⁻¹ x x
  apply mul_left_cancel₀ hcn
  calc
    _ = ∫ x, gramFourier B ψ f x * halfPhase B ψ x ∂rectangleMeasure k 1 n := by
      unfold phaseResponse
      rw [← tensor (fun u => bicharacterFourier volume (A 1) g u * A (2 : k)⁻¹ u u)
        (fun v => bicharacterFourier μ (D 1) h v * D (2 : k)⁻¹ v v), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hq, show gramFourier B ψ f x = _ from split_fourier B ψ b hb g h x]
      dsimp only [A, D, μ, c]
      ring
    _ = ∫ x, f x * (halfPhase B ψ x)⁻¹ ∂rectangleMeasure k 1 n :=
      (adelicPhase B hB ψ hψ f hf).2.2
    _ = _ := by
      unfold inversePhaseIntegral
      rw [← tensor (fun u => g u * (A (2 : k)⁻¹ u u)⁻¹)
        (fun v => h v * (D (2 : k)⁻¹ v v)⁻¹)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hq, mul_inv]
      dsimp only [f]
      ring

end PhaseSeparation

theorem phaseSeparation : PhaseSeparationStatement.{u} := by
  intro k _ _ _ n B hB ψ hψ b hb g h hl hc
  exact PhaseSeparation.split_integrals B ψ b hb g h hl hc hB hψ

end Langlands.Endoscopy.LieGlobal
