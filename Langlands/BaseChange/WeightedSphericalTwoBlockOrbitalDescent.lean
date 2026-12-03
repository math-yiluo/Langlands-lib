import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.OrdinarySphericalTwoBlockOrbitalDescent
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation
import Langlands.Representation.RankinSelberg.TwoBlockJacquetConvergence.RadicalIwasawa

/-! # Determinant-weighted orbital descent in the spherical two-block coordinates -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure Langlands.GeneralLinear Langlands.JacquetLanglands
open Langlands.GodementJacquet.TwoBlock Langlands.RankinSelberg Langlands.RankinSelberg.TwoBlockJacquet
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.Unramified
open Langlands.HarmonicAnalysis _root_.Topology
open scoped NNReal

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance weightedDescentFieldMeasurable : MeasurableSpace F.Carrier := borel _
local instance weightedDescentFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance weightedDescentFieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance weightedDescentFieldSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance weightedDescentGLLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace F.Carrier n
local instance weightedDescentGLSecondCountable (n : ℕ) : SecondCountableTopology (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier n
local instance weightedDescentGLSigmaCompact (n : ℕ) : SigmaCompactSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_sigmaCompactSpace F.Carrier n
local instance weightedDescentGLHaarRightInvariant (n : ℕ) :
    (generalLinearHaar F.Carrier n).IsMulRightInvariant :=
  generalLinearHaarRightInvariant F.Carrier n

private theorem isClosed_orbitalCentralizer {n : ℕ} (g : GeneralLinear n F.Carrier) :
    IsClosed (glCentralizer g : Set (GeneralLinear n F.Carrier)) := by
  rw [glCentralizer_eq_centralizer]
  exact Set.isClosed_centralizer _

private theorem weightedSphericalOrbit_compactContinuous {r : ℕ}
    (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
    (g : GeneralLinear (r + 1) F.Carrier) (hg : IsRegularSemisimple g)
    (hw : ∀ c ∈ glCentralizer g, (κ.comp GeneralLinear.determinant) c = 1)
    (f : SphericalHeckeAlgebra F r) :
    Continuous (weightedOrbitFunction (κ.comp GeneralLinear.determinant) g hw ⇑f) ∧
      HasCompactSupport (weightedOrbitFunction (κ.comp GeneralLinear.determinant) g hw ⇑f) := by
  let φ : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier) := f.val
  refine ⟨?_, ?_⟩
  · apply (leftQuotient_isOpenQuotientMap (glCentralizer g)).isQuotientMap.continuous_iff.mpr
    change Continuous (fun x : GeneralLinear (r + 1) F.Carrier =>
      (κ (GeneralLinear.determinant x) : ℂ) * f (x⁻¹ * g * x))
    exact (continuous_subtype_val.comp
      (hκ.comp (F.canonicalTopologicalData.generalLinearDeterminant (r + 1)).continuous)).mul
      (φ.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  · have hs : Function.support (weightedOrbitFunction (κ.comp GeneralLinear.determinant) g hw ⇑f) ⊆
        Function.support (twistedOrbitFunction (MonoidHom.id _) g ⇑f) := by
      intro q
      induction q using Quotient.inductionOn with
      | h x =>
        change (κ (GeneralLinear.determinant x) : ℂ) * f (x⁻¹ * g * x) ≠ 0 →
          f (x⁻¹ * g * x) ≠ 0
        exact fun h hzero => h (by rw [hzero, mul_zero])
    exact (hasCompactSupport_regularSemisimpleOrbitFunction g hg φ.hasCompactSupport).of_isClosed_subset
      isClosed_closure (closure_mono hs)

variable {r : ℕ} {m : Fin 2 → ℕ} (h : ∑ i, (m i + 1) = r + 1)

local notation "B" => succBlockShape m h
local notation "M" => BlockShape.Levi B F.Carrier
local notation "G" => GeneralLinear (r + 1) F.Carrier
local notation "Rect" => Matrix (Fin (m 0 + 1)) (Fin (m 1 + 1)) F.Carrier
local notation "T" => F.canonicalTopologicalData

/-- The two-block expansion for a spherical orbital integral weighted by a continuous
character of the determinant. The centralizer Haar measures may differ by the specified
positive scalar after transport from the two blocks. -/
def WeightedSphericalTwoBlockOrbitalDescentAt (κ : F.Carrierˣ →* Circle) (L : M) : Prop :=
  Continuous κ →
  (∀ g ∈ sphericalOpenSubgroup F r, (κ.comp GeneralLinear.determinant) g = 1) →
  IsRegularSemisimple ((B).leviEmbedding F.Carrier L) →
  (∀ i : Fin 2, IsRegularSemisimple (L i)) →
  ∀ (hCop : Pairwise fun i j => IsCoprime (L i).val.charpoly (L j).val.charpoly),
  (∀ c ∈ glCentralizer ((B).leviEmbedding F.Carrier L), (κ.comp GeneralLinear.determinant) c = 1) →
  (∀ (i : Fin 2) c, c ∈ glCentralizer (L i) → (κ.comp GeneralLinear.determinant) c = 1) →
  ∀ (μ : ∀ i : Fin 2, Measure (glCentralizer (L i)))
    [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    (ν : ∀ i : Fin 2, Measure (LeftQuotient (glCentralizer (L i)))),
  (∀ i, IsCompatible (glCentralizer (L i)) (sphericalHaar F (m i)) (μ i) (ν i)) →
  ∀ (μγ : Measure (glCentralizer ((B).leviEmbedding F.Carrier L))) [μγ.IsHaarMeasure]
    [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer ((B).leviEmbedding F.Carrier L)))),
  IsCompatible _ (sphericalHaar F r) μγ νγ →
  ∀ c : ℝ≥0, c ≠ 0 →
    μγ = c • Measure.map (ordinaryLeviCentralizerEquiv F h L hCop)
      (finTwoSubgroupMeasure (fun i => glCentralizer (L i)) (μ 0) (μ 1)) →
  ∀ (dx : Measure Rect) [dx.IsAddHaarMeasure],
    dx {x | ∀ i j, x i j ∈ (ValuativeRel.valuation F.Carrier).integer} = 1 →
  ∀ (f : SphericalHeckeAlgebra F r) (N : ℕ)
    (α : Fin N → SphericalHeckeAlgebra F (m 0))
    (β : Fin N → SphericalHeckeAlgebra F (m 1)),
    (∀ V : M, ((T).leviHalfModulus B V : ℂ) *
      (∫ x, f (parabolicPoint h (V, x)) ∂dx) = ∑ j, α j (V 0) * β j (V 1)) →
    kappaOrbitalIntegral κ ((B).leviEmbedding F.Carrier L) νγ ⇑f =
      ordinaryTwoBlockOrbitalFactor F h L c * ∑ j,
        kappaOrbitalIntegral κ (L 0) (ν 0) ⇑(α j) * kappaOrbitalIntegral κ (L 1) (ν 1) ⇑(β j)

set_option maxHeartbeats 3500000 in
/-- For determinant weighting the ordinary two-block descent factor is unchanged. -/
theorem weightedSphericalTwoBlockOrbitalDescentAt (κ : F.Carrierˣ →* Circle) (L : M) :
    WeightedSphericalTwoBlockOrbitalDescentAt F h κ L := by
  classical
  intro hκ hκK hreg hRegBlocks hCop hω hωBlocks μ _ _ ν hν μγ _ _ νγ hνγ
  intro c hc hScale dx _ hdx f N α β hExpansion
  let γ := (B).leviEmbedding F.Carrier L
  let H := glCentralizer γ
  let C := fun i : Fin 2 => glCentralizer (L i)
  let A := Subgroup.pi Set.univ C
  let e : A ≃ₜ* H := ordinaryLeviCentralizerEquiv F h L hCop
  have he (a : A) : (e a).val = (B).leviEmbedding F.Carrier a.val := rfl
  let νA := finTwoQuotientMeasure C (ν 0) (ν 1)
  let μA := finTwoSubgroupMeasure C (μ 0) (μ 1)
  have hC (i : Fin 2) : IsClosed (C i : Set (GeneralLinear (m i + 1) F.Carrier)) :=
    isClosed_orbitalCentralizer F (L i)
  let : ∀ i : Fin 2, LocallyCompactSpace (C i) := fun i => (hC i).locallyCompactSpace
  let : ∀ i : Fin 2, SecondCountableTopology (C i) := fun _ =>
    IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i : Fin 2, LocallyCompactSpace (LeftQuotient (C i)) := fun i =>
    leftQuotient_locallyCompactSpace (C i)
  let : ∀ i : Fin 2, SecondCountableTopology (LeftQuotient (C i)) := fun i =>
    (leftQuotient_isOpenQuotientMap (C i)).secondCountableTopology
  let : ∀ i, (ν i).Regular := fun i => (hν i).regular
  let : μA.IsMulRightInvariant := by dsimp only [μA, C]; infer_instance
  have h_A : IsClosed (A : Set M) := isClosed_set_pi (fun i _ => hC i)
  have hνA : IsCompatible A (Measure.pi fun i => generalLinearHaar F.Carrier (m i)) μA νA := by
    apply finTwoQuotientMeasure_isCompatible C hC
    · rw [← sphericalHaar_eq_generalLinearHaar]
      exact hν 0
    · rw [← sphericalHaar_eq_generalLinearHaar]
      exact hν 1
  let ω : G →* Circle := κ.comp GeneralLinear.determinant
  let φ := weightedOrbitFunction ω γ hω ⇑f
  obtain ⟨hφ, hφ₀⟩ :=
    weightedSphericalOrbit_compactContinuous F κ hκ γ hreg hω f
  have hInv (q : LeftQuotient H) (k : sphericalOpenSubgroup F r) :
      φ (rightTranslate H k.val q) = φ q := by
    induction q using Quotient.inductionOn with
    | h U =>
      change (ω (U * k.val) : ℂ) * f ((U * k.val)⁻¹ * γ * (U * k.val)) =
        (ω U : ℂ) * f (U⁻¹ * γ * U)
      have hk : ω k.val = 1 := hκK _ k.property
      rw [map_mul, hk, mul_one]
      congr 1
      have hMul : (U * k.val)⁻¹ * γ * (U * k.val) =
          (k⁻¹).val * (U⁻¹ * γ * U) * k.val := by
        change (U * k.val)⁻¹ * γ * (U * k.val) = k.val⁻¹ * (U⁻¹ * γ * U) * k.val
        simp only [mul_inv_rev, mul_assoc]
      rw [hMul, Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ f k,
        Hecke.HeckeAlgebra.Corner.leftInvariant _ _ _ f k⁻¹]
  have hOrb := integral_twoBlock_leviRadicalQuotientPoint F h A H e he h_A
    (isClosed_orbitalCentralizer F γ) μA μγ c hc hScale νA νγ hνA hνγ dx hdx φ hφ hφ₀ hInv
  let qCoord := finTwoLeftQuotientHomeomorph C
  let a (j : Fin N) := weightedOrbitFunction (κ.comp GeneralLinear.determinant) (L 0) (hωBlocks 0) ⇑(α j)
  let b (j : Fin N) := weightedOrbitFunction (κ.comp GeneralLinear.determinant) (L 1) (hωBlocks 1) ⇑(β j)
  let D : ℂ := (((T).normalizedAbsHom (ordinaryRadicalMatrix h L).det)⁻¹ : ℝ≥0).toReal
  let δ : ℂ := ((T).leviHalfModulus B L : ℂ)
  have hδ : δ ≠ 0 := Units.ne_zero _
  have hInner (q : LeftQuotient A) :
      (∫ x, φ (leviRadicalQuotientPoint h A H e he (q, x)) ∂dx) =
        D * δ⁻¹ * ∑ j, a j (qCoord q).1 * b j (qCoord q).2 := by
    induction q using Quotient.inductionOn with
    | h U =>
      let V : M := U⁻¹ * L * U
      let w₀ : ℂ := κ (GeneralLinear.determinant (U 0))
      let w₁ : ℂ := κ (GeneralLinear.determinant (U 1))
      have hChar (i : Fin 2) : (V i).val.charpoly = (L i).val.charpoly := by
        change ((U i)⁻¹ * L i * U i).val.charpoly = _
        simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
      have hVCop : Pairwise fun i j => IsCoprime (V i).val.charpoly (V j).val.charpoly := by
        simpa only [hChar] using hCop
      have hConj (x : Rect) : φ (leviRadicalQuotientPoint h A H e he (leftQuotientMap A U, x)) =
          (w₀ * w₁) * f ((upperRadical h F.Carrier x)⁻¹ * (B).leviEmbedding F.Carrier V *
            upperRadical h F.Carrier x) := by
        rw [leviRadicalQuotientPoint_mk]
        let z := parabolicPoint h (U, x)
        change (κ (GeneralLinear.determinant z) : ℂ) * f (z⁻¹ * γ * z) = _
        simp only [z, parabolicPoint, map_mul,
          TwoBlockConvergence.determinant_upperRadical,
          Langlands.Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding,
          Fin.prod_univ_two, mul_one, Circle.coe_mul, γ, V, w₀, w₁, map_inv, mul_inv_rev, mul_assoc]
      change (∫ x, φ (leviRadicalQuotientPoint h A H e he (leftQuotientMap A U, x)) ∂dx) = _
      simp_rw [hConj]
      let f₀ : SchwartzBruhat G := f.val
      rw [integral_const_mul,
        integral_upperRadical_conj_leviEmbedding F h V hVCop dx ⇑f f₀.continuous,
        ordinaryRadicalMatrix_det_conj h L U, NNReal.smul_def, Complex.real_smul]
      have hHalf : ((T).leviHalfModulus B V : ℂ) = δ := by
        let χ := (T).leviHalfModulus B
        have hχ : χ V = χ L := by
          rw [show V = U⁻¹ * L * U from rfl, map_mul, map_mul, map_inv,
            mul_comm (χ U)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
        exact congrArg Units.val hχ
      have hs := hExpansion V
      rw [hHalf] at hs
      have hSum : (∑ j, a j (qCoord (leftQuotientMap A U)).1 *
          b j (qCoord (leftQuotientMap A U)).2) =
          (w₀ * w₁) * ∑ j, α j (V 0) * β j (V 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [show qCoord (leftQuotientMap A U) =
          (leftQuotientMap (C 0) (U 0), leftQuotientMap (C 1) (U 1)) from rfl]
        change (w₀ * α j (V 0)) * (w₁ * β j (V 1)) = _
        ring
      change (w₀ * w₁) * (D * (∫ x, f (parabolicPoint h (V, x)) ∂dx)) =
        D * δ⁻¹ * ∑ j, a j (qCoord (leftQuotientMap A U)).1 * b j (qCoord (leftQuotientMap A U)).2
      rw [hSum, ← hs]
      calc
        _ = D * ((δ⁻¹ * δ) * ((w₀ * w₁) * (∫ x, f (parabolicPoint h (V, x)) ∂dx))) := by
          rw [inv_mul_cancel₀ hδ, one_mul]
          ring
        _ = _ := by ring
  have hIntA (j : Fin N) : Integrable (a j) (ν 0) := by
    obtain ⟨ha, ha₀⟩ := weightedSphericalOrbit_compactContinuous F κ hκ (L 0) (hRegBlocks 0)
      (hωBlocks 0) (α j)
    exact ha.integrable_of_hasCompactSupport ha₀
  have hIntB (j : Fin N) : Integrable (b j) (ν 1) := by
    obtain ⟨hb, hb₀⟩ := weightedSphericalOrbit_compactContinuous F κ hκ (L 1) (hRegBlocks 1)
      (hωBlocks 1) (β j)
    exact hb.integrable_of_hasCompactSupport hb₀
  have hIntProd (j : Fin N) : Integrable (fun q => a j (qCoord q).1 * b j (qCoord q).2) νA := by
    apply (integrable_map_equiv qCoord.symm.toMeasurableEquiv _).mpr
    change Integrable (fun q => a j (qCoord (qCoord.symm q)).1 * b j (qCoord (qCoord.symm q)).2)
      ((ν 0).prod (ν 1))
    simpa only [Homeomorph.apply_symm_apply] using (hIntA j).mul_prod (hIntB j)
  have hTerms (j : Fin N) :
      (∫ q, a j (qCoord q).1 * b j (qCoord q).2 ∂νA) =
        kappaOrbitalIntegral κ (L 0) (ν 0) ⇑(α j) * kappaOrbitalIntegral κ (L 1) (ν 1) ⇑(β j) := by
    rw [kappaOrbitalIntegral, dite_eq_left (hωBlocks 0),
      kappaOrbitalIntegral, dite_eq_left (hωBlocks 1)]
    change (∫ q, a j (qCoord q).1 * b j (qCoord q).2
        ∂Measure.map qCoord.symm.toMeasurableEquiv ((ν 0).prod (ν 1))) = _
    rw [integral_map_equiv]
    change (∫ q, a j (qCoord (qCoord.symm q)).1 * b j (qCoord (qCoord.symm q)).2
        ∂(ν 0).prod (ν 1)) = _
    simp only [Homeomorph.apply_symm_apply]
    exact integral_prod_mul (a j) (b j)
  rw [kappaOrbitalIntegral, dite_eq_left hω]
  change (∫ q, φ q ∂νγ) = _
  rw [hOrb]
  simp_rw [hInner, integral_const_mul]
  rw [integral_finsetSum _ (fun j _ => hIntProd j)]
  simp only [hTerms, ordinaryTwoBlockOrbitalFactor, D, δ, mul_assoc]

end Langlands.BaseChange
