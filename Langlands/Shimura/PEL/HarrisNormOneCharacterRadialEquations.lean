import Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction
import Langlands.Shimura.PEL.HarrisNormOneCartanRadialSlice
import Langlands.Shimura.PEL.HarrisNormOneCharacterEigendistribution
import Langlands.Shimura.PEL.HarrisNormOneHarishChandraRegularity
import Langlands.Shimura.PEL.HarrisNormOneRegularCartanDiagonalization
import Langlands.Shimura.PEL.HarrisRegularCharacterInvariance

/-! # Central eigen-equations of regular Harris Cartan character profiles -/

noncomputable section

open Algebra Filter Function MeasureTheory NumberField Set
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
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => I → Mat
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I₁ G₁
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "S(" a ")" => (conjugationDifference I₁ a).ker
local notation "ρ" => normOneConjugatedMatrixRealization D C
local notation "e" => normOneConjugatedLieEquiv D C
local notation "R" => rightRegularTestEnvelopingAction (E := ↥𝔧) (G := G₁)

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace
private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ
private local instance : SecondCountableTopology G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact secondCountableTopology_normOne σ
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem regular_of_diagonalization (b : G₁) (s : Mˣ) (z : I → Fin n → ℂ)
    (hb : ρ s b = fun v => Matrix.diagonal (z v)) :
    IsRegularSemisimple D C b.val ↔ ∀ v, Injective (z v) := by
  have hroots (v : I) :
      (pointMatrices D C b.val v).charpoly.roots = Finset.univ.val.map (z v) := by
    let u : Matˣ := (MulEquiv.piUnits s) v
    rw [normOneConjugatedMatrixRealization_apply] at hb
    have hmat : (u : Mat) * pointMatrices D C b.val v * ((u⁻¹ : Matˣ) : Mat) =
        Matrix.diagonal (z v) := congrFun hb v
    apply charpoly_roots_eq_of_mul_eq_diagonal _ u⁻¹
    rw [← hmat, ← mul_assoc, u.inv_mul_cancel_left]
  constructor
  · intro hb' v
    have hnodup := hb' v
    rw [hroots v] at hnodup
    exact fun i j hij => Multiset.inj_on_of_nodup_map hnodup i (by simp) j (by simp) hij
  · intro hz v
    rw [hroots v]
    exact (Multiset.nodup_map_iff_of_injective (hz v)).mpr Finset.univ.nodup

/-- In any diagonalization of a regular norm-one Cartan slice, the product Vandermonde
times the regular tempered character satisfies the radial central eigen-equations. The
coordinate directions and eigenvalues are shared by all regular parameters in the slice. -/
def HarrisNormOneCharacterRadialEquationsStatement : Prop :=
  ∀ (χ : Subgroup.center Gᵣ →* ℂˣ) (μ : Measure (normOne D.rationalInvolution)),
    μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : Gᵣ → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∀ (a : G₁) (s : Mˣ) (c : I → Fin n → ℂ),
      (ρ s a = fun v => Matrix.diagonal (c v)) → (∀ v, Injective (c v)) →
      let η := subspaceParameterProduct I₁ (G := G₁) S(a)
      let L := matrixSliceWeight (e s) η
      let A := fun x v i => matrixSliceCoordinateGerm x (L v i) (c v i)
      let θ := fun y : S(a) => Θ (a * η y).val
      ∃ (d : I → Fin n → ℂ ⊗[ℝ] S(a)) (eigenvalue : I → ℕ → ℂ),
        (∀ v i, e s ((sliceTangent η).toLinearMap.baseChange ℂ (d v i)) =
          Kostant.unit ℂ (fun _ : I => n) v i i) ∧
        ∀ x : S(a), IsRegularSemisimple D C (a * η x).val →
          ∃ hx : ContDiffAt ℝ ∞ θ x,
            let ψ := (∏ v, Matrix.det (Matrix.vandermonde (A x v))) * ofFunction θ hx
            ∀ v r, matrixRadialSpectralEvaluation
              (fun i => (complexDirectional x (d v i)).toLinearMap)
              (fun i j => complexDirectional_commute x (d v i) (d v j))
              (matrixRadialPolynomialSymbol ℂ r) ψ = eigenvalue v r • ψ

theorem harrisNormOneCharacterRadialEquations :
    HarrisNormOneCharacterRadialEquationsStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hPχ hΘ a s c ha hc
  let : μ.IsHaarMeasure := hμ
  let η := subspaceParameterProduct I₁ (G := G₁) S(a)
  let L := matrixSliceWeight (e s) η
  let coordinate := fun v i => matrixSliceCoordinate (L v i) (c v i)
  let θ₁ := fun y : G₁ => Θ y.val
  let θ := fun y : S(a) => θ₁ (a * η y)
  let A := fun x v i => matrixSliceCoordinateGerm x (L v i) (c v i)
  obtain ⟨hcoord, d, hd, hformula⟩ := harrisNormOneCartanRadialSlice D C a s c ha hc
  have hreg := harrisNormOneHarishChandraRegularity D C
    ⟨a, (regular_of_diagonalization D C a s c ha).mpr hc⟩
  have hcontinuous : ContinuousOn θ₁ {y | IsHarishChandraRegular I₁ y} :=
    hΘ.1.comp continuous_subtype_val.continuousOn (fun y hy => (hreg y).mp hy)
  obtain ⟨_, _, _, _, T, _, hT, htrace⟩ :=
    harrisNormOneCharacterEigendistribution D C χ μ hμ P Θ hP hPχ hΘ
  let Z (v : I) (r : ℕ) : U :=
    matrixSliceEnvelopingMap (e s) (Kostant.gel ℂ (fun _ : I => n) v r)
  have hZ (v : I) (r : ℕ) (u : U) : Commute (Z v r) u := by
    let m := Langlands.Algebra.LieEnvelopingEquiv.enveloping (e s).symm
    have hz : Z v r ∈ Subalgebra.center ℂ U :=
      Subalgebra.map_center_le_center (f := m.toAlgHom) m.surjective
        ⟨_, Kostant.gel_mem_center ℂ (fun _ : I => n) v r, rfl⟩
    exact (Subalgebra.mem_center_iff.mp hz u).symm
  choose eigenvalue heigenvalue using fun v r => hT.2 (Z v r) (hZ v r)
  refine ⟨d, eigenvalue, hd, ?_⟩
  intro x hx
  obtain ⟨V, hxV, hV, f, hf, heq⟩ :=
    harishChandraRegularEigenfunction (E := ↥𝔧) μ
      (isHarishChandraClass_normOne D C) (isMulRightInvariant_normOne D C μ)
      T θ₁ hT hcontinuous (fun φ => ⟨(htrace φ).2.1, (htrace φ).2.2.2⟩)
      (a * η x) ((hreg _).mpr hx)
  have hs : ContMDiff 𝓘(ℝ, S(a)) I₁ ∞ (fun y => a * η y) :=
    contMDiff_const.mul (contMDiff_subspaceParameterProduct I₁ (G := G₁) S(a))
  have hnear : ∀ᶠ y in 𝓝 x, a * η y ∈ V :=
    hs.continuous.continuousAt.eventually (V.isOpen.mem_nhds hxV)
  have hinv : ∀ᶠ y in 𝓝 x, IsConjugationInvariantNear (f : G₁ → ℂ) (a * η y) := by
    filter_upwards [hnear] with y hy
    refine ⟨V, V.isOpen, hy, fun p q hp hqp => ?_⟩
    have hconj := harrisRegularCharacterInvariance D C χ μ hμ P Θ hPχ hΘ
      ((hreg p).mp (hV hp)) (isConj_iff.mpr ⟨q.val, rfl⟩)
    exact (hf hqp).trans (hconj.symm.trans (hf hp).symm)
  have hθ : ContDiffAt ℝ ∞ θ x :=
    (contMDiff_iff_contDiff.mp (f.contMDiff.comp hs)).contDiffAt.congr_of_eventuallyEq
      (hnear.mono fun _ hy => (hf hy).symm)
  refine ⟨hθ, ?_⟩
  intro ψ v r
  let Q := rightEnvelopingSliceEvaluation (fun y => a * η y) hs x f
  have hR (u : U) : ContDiffAt ℝ ∞ ((R u f : G₁ → ℂ) ∘ fun y => a * η y) x :=
    (contMDiff_iff_contDiff.mp ((R u f).contMDiff.comp hs)).contDiffAt
  have hQone : Q 1 = ofFunction θ hθ := by
    change ofFunction _ (hR 1) = ofFunction θ hθ
    apply ofFunction_eq_iff.mpr
    filter_upwards [hnear] with y hy
    change (R (1 : U) f : G₁ → ℂ) (a * η y) = θ y
    simpa only [map_one, Module.End.one_apply] using hf hy
  have hQ : Q (Z v r) = eigenvalue v r • ofFunction θ hθ := by
    change ofFunction _ (hR (Z v r)) =
      ofFunction (fun y => eigenvalue v r * θ y) (contDiffAt_const.mul hθ)
    apply ofFunction_eq_iff.mpr
    filter_upwards [hnear] with y hy
    exact (heq (Z v r) (eigenvalue v r) (hZ v r) (heigenvalue v r) hy).trans
      (congrArg (eigenvalue v r * ·) (hf hy))
  have hradial := hformula x
    ((regular_of_diagonalization D C (a * η x) s (fun v i => coordinate v i x)
      (hcoord x)).mp hx) f hinv v r
  change (∏ j, Matrix.det (Matrix.vandermonde (A x j))) * Q (Z v r) = _ at hradial
  rw [hQ, mul_smul_comm, hQone] at hradial
  exact hradial.symm

end Langlands.Shimura.KottwitzReal
