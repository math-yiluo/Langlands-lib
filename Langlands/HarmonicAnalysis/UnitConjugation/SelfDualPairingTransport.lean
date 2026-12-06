import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Transport of self-dual Haar measures for pairings -/

noncomputable section

open MeasureTheory

namespace Langlands.HarmonicAnalysis

section Bicharacters

variable {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [CompactOpenExhaustion X]
  [MeasurableSpace X] [BorelSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [CompactOpenExhaustion Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Two additive homeomorphisms which intertwine the two arguments of a bicharacter
and induce the same pushforward transport its self-dual measure. -/
theorem map_selfDualMeasure_of_compatible_equivs
    {eX : X → X → ℂ} {eY : Y → Y → ℂ}
    (hX : IsSelfDualBicharacter eX) (hY : IsSelfDualBicharacter eY)
    (a b : X ≃ₜ+ Y) (he : ∀ x y, eY (a x) (b y) = eX x y)
    (hm : (selfDualMeasure eX).map b = (selfDualMeasure eX).map a) :
    (selfDualMeasure eX).map a = selfDualMeasure eY := by
  let μ := selfDualMeasure eX
  let ν := μ.map a
  let : μ.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure hX
  let : ν.IsAddHaarMeasure := a.isAddHaarMeasure_map μ
  have ha : MeasurePreserving a μ ν := ⟨a.continuous.measurable, rfl⟩
  have hb : MeasurePreserving b μ ν := ⟨b.continuous.measurable, hm⟩
  have hFa (f : Y → ℂ) (x : X) :
      bicharacterFourier ν eY f (a x) = bicharacterFourier μ eX (f ∘ b) x := by
    rw [bicharacterFourier_apply, ← hb.integral_comp b.toHomeomorph.measurableEmbedding]
    simp only [bicharacterFourier_apply, Function.comp_apply, he]
  have hFb (f : Y → ℂ) (x : X) :
      bicharacterFourier ν eY f (b x) = bicharacterFourier μ eX (f ∘ a) x := by
    rw [bicharacterFourier_apply, ← ha.integral_comp a.toHomeomorph.measurableEmbedding]
    simp only [bicharacterFourier_apply, Function.comp_apply]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change eY (b x) (a y) * f (a y) = eX x y * f (a y)
      rw [hY.symm (b x), he, hX.symm y]
  apply (eq_selfDualMeasure_iff hY ν).mp
  intro f hf y
  obtain ⟨x, rfl⟩ := a.surjective y
  have hφ : f ∘ a ∈ schwartzBruhatSubmodule X :=
    ⟨hf.1.comp_continuous a.continuous, hf.2.comp_homeomorph a.toHomeomorph⟩
  have hcomp : bicharacterFourier ν eY f ∘ b = bicharacterFourier μ eX (f ∘ a) :=
    funext (hFb f)
  rw [hFa, hcomp, bicharacterFourier_bicharacterFourier_selfDualMeasure hX hφ]
  simp

end Bicharacters

namespace UnitConjugation

section PairingMeasure

variable {F : Type*} [Field F] [TopologicalSpace F] {V : Type*} [AddCommGroup V] [Module F V]
  [TopologicalSpace V] [MeasurableSpace V]

/-- The value of `selfDualMeasure` at the bicharacter `(x, y) ↦ ψ (B x y)` of a pairing.
It is an additive Haar measure satisfying double Fourier inversion on every function in
`schwartzBruhatSubmodule V` if such a Haar measure exists, and the zero measure otherwise.
Such a Haar measure exists for a symmetric nondegenerate pairing on a finite-dimensional
space over a nonarchimedean local field, when `V` carries its module topology and Borel
σ-algebra (`isSelfDualBicharacter_pairingCharacter`, `isAddHaarMeasure_selfDualMeasure`).
For the zero pairing on `ℚ_p` with its usual topology and Borel σ-algebra no such Haar
measure exists, and the value is the zero measure. -/
def pairingSelfDualMeasure (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F V) :
    Measure V :=
  selfDualMeasure (pairingCharacter ψ B)

end PairingMeasure

/-- The self-dual measures for two symmetric nondegenerate pairings agree in
linear coordinates if the change of pairing in one argument has unit Haar modulus. -/
theorem map_selfDualMeasure_pairing_of_modulus_eq_one
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    [TopologicalSpace V] [TopologicalSpace W] [IsModuleTopology F V] [IsModuleTopology F W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F V) (B' : LinearMap.BilinForm F W)
    (hB : B.IsSymm) (hB' : B'.IsSymm) (hnd : B.Nondegenerate) (hnd' : B'.Nondegenerate)
    (e : V ≃ₗ[F] W) (l : V ≃ₗ[F] V)
    (h : ∀ x y, B' (e x) (e (l y)) = B x y)
    (hd : distribHaarChar F (LinearEquiv.det l) = 1) :
    (pairingSelfDualMeasure ψ B).map e = pairingSelfDualMeasure ψ B' := by
  unfold pairingSelfDualMeasure
  let : IsFiniteDimensionalOverLocalField F V := ⟨inferInstance, inferInstance⟩
  let : IsFiniteDimensionalOverLocalField F W := ⟨inferInstance, inferInstance⟩
  let := IsModuleTopology.isTopologicalAddGroup F V
  let := IsModuleTopology.isTopologicalAddGroup F W
  let a := linearEquivToContinuousAddEquiv e
  let b := linearEquivToContinuousAddEquiv (l.trans e)
  let μ := selfDualMeasure (pairingCharacter ψ B)
  have hX := isSelfDualBicharacter_pairingCharacter ψ hB hnd
  have hY := isSelfDualBicharacter_pairingCharacter ψ hB' hnd'
  let : μ.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure hX
  have hmap : μ.map b = μ.map a := by
    change μ.map (e ∘ l) = μ.map e
    have he : Measurable (e : V → W) := a.continuous.measurable
    have hl : Measurable (l : V → V) :=
      (linearEquivToContinuousAddEquiv l).continuous.measurable
    rw [← Measure.map_map he hl]
    rw [map_linearEquiv_addHaar μ l, hd, inv_one, one_smul]
  exact map_selfDualMeasure_of_compatible_equivs hX hY a b
    (fun x y => congrArg ψ.complex (h x y)) hmap

/-- Equal Gram determinants in corresponding bases give equal self-dual Haar measures
in those coordinates. -/
theorem map_selfDualMeasure_pairing_of_det_eq
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    [TopologicalSpace V] [TopologicalSpace W] [IsModuleTopology F V] [IsModuleTopology F W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F V) (B' : LinearMap.BilinForm F W)
    (hB : B.IsSymm) (hB' : B'.IsSymm) (hnd : B.Nondegenerate) (hnd' : B'.Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F V) (e : V ≃ₗ[F] W)
    (hdet : (B.toMatrix b).det = (B'.toMatrix (b.map e)).det) :
    (pairingSelfDualMeasure ψ B).map e = pairingSelfDualMeasure ψ B' := by
  let B₀ := LinearMap.BilinForm.congr e.symm B'
  have hn₀ : B₀.Nondegenerate := hnd'.congr e.symm
  let l := (B.toDual hnd).trans (B₀.toDual hn₀).symm
  have he (x y : V) : B' (e x) (e (l y)) = B x y := by
    rw [hB'.eq (e x), ← hB.eq y x]
    change B₀ ((B₀.toDual hn₀).symm (B.toDual hnd y)) x = B y x
    exact LinearMap.BilinForm.apply_toDual_symm_apply _ _
  have hmat : B₀.toMatrix b = B'.toMatrix (b.map e) := by
    ext i j
    simp [B₀]
  have hcomp : B₀.compRight l.toLinearMap = B := by
    ext x y
    exact he x y
  have hprod := congrArg (fun P : LinearMap.BilinForm F V => (P.toMatrix b).det) hcomp
  change ((B₀.compRight l.toLinearMap).toMatrix b).det = (B.toMatrix b).det at hprod
  rw [LinearMap.BilinForm.toMatrix_compRight, Matrix.det_mul, LinearMap.det_toMatrix,
    hdet, ← hmat] at hprod
  have hn : (B₀.toMatrix b).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn₀
  have hl : LinearEquiv.det l = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_one]
    exact mul_left_cancel₀ hn (hprod.trans (mul_one _).symm)
  exact map_selfDualMeasure_pairing_of_modulus_eq_one ψ B B' hB hB' hnd hnd' e l he
    (by rw [hl, map_one])

end UnitConjugation

end Langlands.HarmonicAnalysis
