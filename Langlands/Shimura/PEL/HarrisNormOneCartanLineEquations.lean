import Langlands.Analysis.SmoothCartesianGermAffineLine
import Langlands.Shimura.PEL.HarrisNormOneCharacterDirectionalEquations

/-! # Ordinary differential equations for Harris Cartan character profiles -/

noncomputable section

open Algebra Filter MeasureTheory NumberField
open Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm Langlands.Archimedean
open Langlands.Geometry.Manifold
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gᵣ" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "S(" a ")" => (conjugationDifference I₁ a).ker
local notation "η(" a ")" => subspaceParameterProduct I₁ (G := G₁) S(a)
local notation "ρ" => normOneConjugatedMatrixRealization D C
local notation "e" => normOneConjugatedLieEquiv D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace
private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Multiply the Cartan character by the product of the Vandermonde determinants
of the slice coordinates at the real places. -/
def harrisNormOneCartanCharacterProfile (Θ : Gᵣ → ℂ) (a : G₁) (s : Mˣ)
    (c : I → Fin n → ℂ) (y : S(a)) : ℂ :=
  (∏ v, (Matrix.vandermonde
    (fun i => matrixSliceCoordinate (matrixSliceWeight (e s) (η(a)) v i) (c v i) y)).det) *
    Θ (a * η(a) y).val

private theorem contDiff_cartanCoordinate (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ)
    (v : I) (i : Fin n) :
    ContDiff ℝ ∞ (matrixSliceCoordinate (matrixSliceWeight (e s) (η(a)) v i) (c v i)) := by
  unfold matrixSliceCoordinate
  exact contDiff_const.mul (ContinuousLinearMap.contDiff _).cexp

private theorem contDiffAt_cartanCharacterProfile (Θ : Gᵣ → ℂ) (a : G₁) (s : Mˣ)
    (c : I → Fin n → ℂ) (x : S(a))
    (hx : ContDiffAt ℝ ∞ (fun y : S(a) => Θ (a * η(a) y).val) x) :
    ContDiffAt ℝ ∞ (harrisNormOneCartanCharacterProfile D C Θ a s c) x := by
  change ContDiffAt ℝ ∞ (fun y : S(a) => (∏ v, (Matrix.vandermonde
    (fun i => matrixSliceCoordinate (matrixSliceWeight (e s) (η(a)) v i) (c v i) y)).det) *
      Θ (a * η(a) y).val) x
  simp_rw [Matrix.det_vandermonde]
  apply ContDiffAt.mul ?_ hx
  apply contDiffAt_prod
  intro v _
  apply contDiffAt_prod
  intro i _
  apply contDiffAt_prod
  intro j _
  exact ((contDiff_cartanCoordinate D C a s c v j).sub
    (contDiff_cartanCoordinate D C a s c v i)).contDiffAt

private theorem cartanCharacterProfile_germ (Θ : Gᵣ → ℂ) (a : G₁) (s : Mˣ)
    (c : I → Fin n → ℂ) (x : S(a))
    (hx : ContDiffAt ℝ ∞ (fun y : S(a) => Θ (a * η(a) y).val) x) :
    (∏ v, (Matrix.vandermonde (fun i =>
      matrixSliceCoordinateGerm x (matrixSliceWeight (e s) (η(a)) v i) (c v i))).det) *
        ofFunction _ hx =
      ofFunction (harrisNormOneCartanCharacterProfile D C Θ a s c)
        (contDiffAt_cartanCharacterProfile D C Θ a s c x hx) := by
  let L := matrixSliceWeight (e s) (η(a))
  let θ (y : S(a)) := Θ (a * η(a) y).val
  let coordinates (v : I) (i : Fin n) := matrixSliceCoordinate (L v i) (c v i)
  let profile : S(a) → ℂ :=
    (∏ v, ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (coordinates v j - coordinates v i)) * θ
  have hprofile : profile = harrisNormOneCartanCharacterProfile D C Θ a s c := by
    funext y
    simp only [profile, Pi.mul_apply, Finset.prod_apply, Pi.sub_apply,
      harrisNormOneCartanCharacterProfile, Matrix.det_vandermonde, θ, coordinates, L]
  let incl : SmoothCartesianGerm x →+* Germ (𝓝 x) ℂ :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  apply Subtype.ext
  change incl ((∏ v, (Matrix.vandermonde
      (fun i => matrixSliceCoordinateGerm x (L v i) (c v i))).det) * ofFunction θ hx) =
    Germ.coeRingHom (𝓝 x) (harrisNormOneCartanCharacterProfile D C Θ a s c)
  rw [← hprofile]
  simp only [profile, Matrix.det_vandermonde, map_mul, map_prod, map_sub]
  rfl

/-- The monic equation for a Cartan direction holds along every affine line in
that direction at its regular parameters. -/
def HarrisNormOneCartanLineEquationsStatement : Prop :=
  ∀ (χ : Subgroup.center Gᵣ →* ℂˣ) (μ : Measure (normOne D.rationalInvolution)),
    μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : Gᵣ → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∀ (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ),
      (ρ s a = fun v => Matrix.diagonal (c v)) → (∀ v, Function.Injective (c v)) →
      ∀ w : S(a), ∃ p : Polynomial ℂ, p.Monic ∧
        ∀ (y : S(a)) (t : ℝ), IsRegularSemisimple D C (a * η(a) (y + t • w)).val →
          let f (r : ℝ) := harrisNormOneCartanCharacterProfile D C Θ a s c (y + r • w)
          ContDiffAt ℝ ∞ f t ∧
            ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * iteratedDeriv j f t = 0

theorem harrisNormOneCartanLineEquations :
    HarrisNormOneCartanLineEquationsStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hPχ hΘ a s c ha hc w
  obtain ⟨p, hp, heq⟩ :=
    harrisNormOneCharacterDirectionalEquations D C χ μ hμ P Θ hP hPχ hΘ a s c ha hc w
  refine ⟨p, hp, fun y t ht => ?_⟩
  obtain ⟨hx, hpol⟩ := heq (y + t • w) ht
  have hprofile := contDiffAt_cartanCharacterProfile D C Θ a s c (y + t • w) hx
  have hline : ContDiff ℝ ∞ (fun r : ℝ => y + r • w) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hcomp := hprofile.comp t hline.contDiffAt
  refine ⟨hcomp, smoothCartesianGermAffineLine y w t _ hprofile p ?_⟩
  rw [← cartanCharacterProfile_germ D C Θ a s c (y + t • w) hx]
  exact hpol

end Langlands.Shimura.KottwitzReal
