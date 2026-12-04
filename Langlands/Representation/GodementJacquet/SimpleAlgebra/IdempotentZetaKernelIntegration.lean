import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentCompactZetaCoefficients
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaUpperIntegration
import Langlands.Representation.GodementJacquet.SimpleAlgebra.SimpleZetaTranslates

/-! # Integrating the compact coefficient kernel in the two zeta charts -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.CentralSimple Langlands.Induction
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open Langlands.Automorphic.DivisionHeckeClass
open scoped ENNReal TensorProduct

universe u uV

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable [TopologicalSpace B] [IsModuleTopology F B] [IsTopologicalRing B] {e : B} (he : IsIdempotentElem e)

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "BlockUnits[" h "]" => (IsIdempotentElem.Corner h)ˣ × (IsIdempotentElem.Corner (IsIdempotentElem.one_sub h))ˣ
local notation "Chart[" K "," h "]" => (K × K) × (BlockUnits[h] × Upper)

variable [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
variable [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]
variable (K : OpenSubgroup Bˣ)

/-- The diagonal unit with its upper coordinate added, as an element of the algebra. -/
def zetaTriangularValue (a : BlockUnits[he]) (z : Upper) : B :=
  (diagonalCornerUnitsEquiv F he a).val.val + z.val

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F B] in
private theorem continuous_zetaTriangularValue :
    Continuous (fun p : BlockUnits[he] × Upper => zetaTriangularValue F he p.1 p.2) := by
  have hD := (diagonalCornerUnitsHomeomorph F he).continuous
  exact (continuous_subtype_val.comp (Units.continuous_val.comp (hD.comp continuous_fst))).add
    (continuous_subtype_val.comp continuous_snd)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsModuleTopology F B]
  [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
  [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner] in
private theorem zetaIwasawaDualPoint_snd (x : Chart[K, he]) :
    (zetaIwasawaDualPoint F he K x).2 = x.1.2.val⁻¹ *
      (zetaParabolicPoint F he (diagonalCornerUnitsEquiv F he x.2.1)⁻¹ (-x.2.2)).val⁻¹ * x.1.1.val := by
  simp only [zetaIwasawaDualPoint, zetaIwasawaPoint, Prod.map_snd, map_inv,
    mul_inv_rev, inv_inv, mul_assoc]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsModuleTopology F B]
  [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
  [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner] in
private theorem zetaParabolicPoint_inv_neg_add (m : Leviˣ) (z : Upper) :
    (((zetaParabolicPoint F he m⁻¹ (-z)).val⁻¹ : Bˣ) : B) =
      m.val.val + (upperCornerMulEquiv F 1 m z).val := by
  let E : Leviˣ →* Bˣ := Units.map (Levi).val.toMonoidHom
  change ((E m⁻¹ * upperCornerUnit F he (-z))⁻¹ : Bˣ).val = _
  rw [mul_inv_rev, map_inv, inv_inv]
  change (1 - (-z).val) * m.val.val = m.val.val + (1 * z.val * m.val.val)
  simp only [Submodule.coe_neg, sub_neg_eq_add, add_mul, one_mul]

section Kernel

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (σ₁ : Representation ℂ (he.Corner)ˣ V₁) (σ₂ : Representation ℂ (he.one_sub.Corner)ˣ V₂)

local notation "τ" => idempotentInducingRepresentation F he σ₁ σ₂
local notation "π" => idempotentInduced F he σ₁ σ₂
local notation "σ" => cornerTensorRepresentation he σ₁ σ₂

variable (D : K → SmoothDual (cornerTensorRepresentation he σ₁ σ₂))
variable (v : SmoothFunctions (parabolicUnits F he) (idempotentInducingRepresentation F he σ₁ σ₂))

/-- Pair the compact kernel with the Levi action on the restriction of the induced section. -/
def zetaCompactPairing (x : K × K) (a : BlockUnits[he]) : ℂ :=
  smoothDualPairing σ (D x.1) (σ a (eval (parabolicUnits F he) τ v x.2.val))

omit [IsTopologicalRing B] [IsModuleTopology F he.Corner] [IsModuleTopology F he.one_sub.Corner] in
private theorem zetaCompactPairing_covariance (p : parabolicUnits F he) (x : K × K) :
    smoothDualPairing σ (D x.1) (eval (parabolicUnits F he) τ v (p.val * x.2.val)) =
      (parabolicHalfModulus F he p : ℂ) *
        zetaCompactPairing F he K σ₁ σ₂ D v x (parabolicCornerHom F he p) := by
  have hcov : eval (parabolicUnits F he) τ v (p.val * x.2.val) =
      τ p (eval (parabolicUnits F he) τ v x.2.val) := v.val.property p x.2.val
  rw [hcov]
  change smoothDualPairing σ (D x.1) ((parabolicHalfModulus F he p : ℂ) •
     (σ (parabolicCornerHom F he p)) (eval (parabolicUnits F he) τ v x.2.val)) = _
  rw [map_smul]
  rfl

variable [Algebra.IsCentral F B] [IsSimpleRing B]
variable [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
variable [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner]

/-- The joint ambient integrand before integrating out the compact parameter. In the
dual integral the section is evaluated at the inverse ambient unit. -/
def zetaCompactKernelIntegrand (dual : Bool) (Φ : SchwartzBruhat B) (s : ℂ) (p : K × Bˣ) : ℂ :=
  Φ p.2.val * smoothDualPairing σ (D p.1)
    (eval (parabolicUnits F he) τ v (p.1.val * (if dual then p.2⁻¹ else p.2))) *
      (reducedNormAbs (F := F) p.2 : ℂ) ^ (s + simpleZetaShift (reducedDegree F B))

omit [IsModuleTopology F he.Corner] [IsModuleTopology F he.one_sub.Corner]
  [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
  [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner] in
private theorem continuous_zetaCompactKernelIntegrand (hD : IsLocallyConstant D)
    (dual : Bool) (Φ : SchwartzBruhat B) (s : ℂ) :
    Continuous (zetaCompactKernelIntegrand F he K σ₁ σ₂ D v dual Φ s) := by
  let : IsTopologicalGroup Bˣ := isTopologicalGroup_units F (B := B)
  have hmap : Continuous (fun p : K × Bˣ => p.1.val * (if dual then p.2⁻¹ else p.2)) := by
    apply (continuous_subtype_val.comp continuous_fst).mul
    cases dual
    · exact continuous_snd
    · exact continuous_snd.inv
  have hv := (eval_isLocallyConstant (parabolicUnits F he) τ v).comp_continuous hmap
  have hP := (hD.comp_continuous continuous_fst).comp₂ hv (fun l w => smoothDualPairing σ l w)
  exact ((Φ.continuous.comp (Units.continuous_val.comp continuous_snd)).mul hP.continuous).mul
    ((continuous_reducedNormAbs_cpow F _).comp continuous_snd)

/-- The translated test times the compact Levi pairing in the additive triangular chart.
The degree weights are inserted separately by the upper-coordinate substitution. -/
def zetaCompactTriangularIntegrand (dual : Bool) (Φ : SchwartzBruhat B) (x : Chart[K, he]) : ℂ :=
  let y := zetaTriangularValue F he x.2.1 x.2.2
  if dual then
    Φ ((x.1.2.val⁻¹).val * y * x.1.1.val.val) * zetaCompactPairing F he K σ₁ σ₂ D v x.1 x.2.1⁻¹
  else
    Φ ((x.1.1.val⁻¹).val * y * x.1.2.val.val) * zetaCompactPairing F he K σ₁ σ₂ D v x.1 x.2.1

omit [Algebra.IsCentral F B] [IsSimpleRing B] [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
  [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner] in
private theorem continuous_zetaCompactTriangularIntegrand
    (hC : Continuous fun x : (K × K) × BlockUnits[he] => zetaCompactPairing F he K σ₁ σ₂ D v x.1 x.2)
    (dual : Bool) (Φ : SchwartzBruhat B) :
    Continuous (zetaCompactTriangularIntegrand F he K σ₁ σ₂ D v dual Φ) := by
  let : IsTopologicalGroup Bˣ := isTopologicalGroup_units F (B := B)
  let : IsTopologicalRing he.Corner := IsModuleTopology.isTopologicalRing F he.Corner
  let : IsTopologicalRing he.one_sub.Corner := IsModuleTopology.isTopologicalRing F he.one_sub.Corner
  let A (x : Chart[K, he]) := if dual then x.2.1⁻¹ else x.2.1
  have hA : Continuous A := by cases dual <;> first | exact continuous_fst.comp continuous_snd | exact (continuous_fst.comp continuous_snd).inv
  have hh : Continuous (fun x : Chart[K, he] => x.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hk : Continuous (fun x : Chart[K, he] => x.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hp := hC.comp (continuous_fst.prodMk hA)
  have hY := (continuous_zetaTriangularValue F he).comp (continuous_snd : Continuous (Prod.snd : Chart[K, he] → _))
  cases dual
  · exact (Φ.continuous.comp (((Units.continuous_val.comp hk.inv).mul hY).mul
      (Units.continuous_val.comp hh))).mul hp
  · exact (Φ.continuous.comp (((Units.continuous_val.comp hh.inv).mul hY).mul
      (Units.continuous_val.comp hk))).mul hp

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

omit [MeasurableSpace Bˣ] [BorelSpace Bˣ] [IsModuleTopology F he.Corner]
  [IsModuleTopology F he.one_sub.Corner] in
private theorem zetaCompactKernelIntegrand_chart (μ : Measure B) [μ.IsAddHaarMeasure]
    (hK : IsCompact (K : Set Bˣ)) (dual : Bool) (Φ : SchwartzBruhat B) (s : ℂ) (x : Chart[K, he]) :
    zetaCompactKernelIntegrand F he K σ₁ σ₂ D v dual Φ s
      ((if dual then zetaIwasawaDualPoint F he K else zetaIwasawaPoint F he K) x) =
    zetaCompactTriangularIntegrand F he K σ₁ σ₂ D v dual Φ
      (x.1, (x.2.1, zetaUpperChange F he dual x.2.1 x.2.2)) *
      zetaRawWeight F he dual s x.2.1 := by
  let k := x.1.1.val
  let h := x.1.2.val
  let a := x.2.1
  let m := diagonalCornerUnitsEquiv F he a
  let z := x.2.2
  let p := zetaParabolicPoint F he m z
  let p' := zetaParabolicPoint F he m⁻¹ (-z)
  let A := reducedNormAbs (F := F) (B := B)
  have hk : A k = 1 := reducedNormAbs_compactUnit F μ K hK x.1.1
  have hh : A h = 1 := reducedNormAbs_compactUnit F μ K hK x.1.2
  have hm : (diagonalCornerUnitsEquiv F he).symm m = a := MulEquiv.symm_apply_apply _ _
  have hfd : A (k⁻¹ * p.val * h) = reducedNormAbs (F := F) a.1 * reducedNormAbs (F := F) a.2 := by
    rw [map_mul, map_mul, map_inv, hk, hh, inv_one, one_mul, mul_one,
      show A p.val = _ from (reducedNormAbs_zetaParabolicPoint F he m z), hm]
  have hbd : A (h⁻¹ * p'.val⁻¹ * k) = reducedNormAbs (F := F) a.1 * reducedNormAbs (F := F) a.2 := by
    rw [map_mul, map_mul, map_inv A h, hh, hk, inv_one, one_mul, mul_one, map_inv,
      show A p'.val = _ from (reducedNormAbs_zetaParabolicPoint F he m⁻¹ (-z)),
      map_inv, hm, Prod.fst_inv, Prod.snd_inv, map_inv, map_inv, mul_inv, inv_inv, inv_inv]
  have hf (w : Upper) : parabolicCornerHom F he (zetaParabolicPoint F he m w) = a :=
    (parabolicCornerHom_zetaParabolicPoint F he m w).trans hm
  have hb : parabolicCornerHom F he p' = a⁻¹ := by
    change parabolicCornerHom F he (zetaParabolicPoint F he m⁻¹ (-z)) = _
    rw [parabolicCornerHom_zetaParabolicPoint, map_inv, hm]
  let pow (g : Bˣ) := (A g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B))
  have h₁ : k * (k⁻¹ * p.val * h) = p.val * h := by simp [mul_assoc]
  have h₂ : k * (h⁻¹ * p'.val⁻¹ * k)⁻¹ = p'.val * h := by simp [mul_inv_rev, mul_assoc]
  cases dual
  · change Φ (↑(k⁻¹ * p.val * h : Bˣ)) * smoothDualPairing σ (D x.1.1)
      (eval (parabolicUnits F he) τ v (k * (k⁻¹ * p.val * h))) * pow (k⁻¹ * p.val * h) = _
    rw [h₁, zetaCompactPairing_covariance F he K σ₁ σ₂ D v p x.1, show parabolicCornerHom F he p = a from hf z]
    simp only [pow, hfd, Units.val_mul, p, zetaParabolicPoint_add]
    change Φ ((k⁻¹).val * (m.val.val + (upperCornerMulEquiv F m 1 z).val) * h.val) *
      ((parabolicHalfModulus F he p : ℂ) * zetaCompactPairing F he K σ₁ σ₂ D v x.1 a) * _ = _
    rw [show parabolicHalfModulus F he p = parabolicHalfModulus F he (zetaParabolicPoint F he m 0)
      from parabolicHalfModulus_zetaParabolicPoint_eq_zero F he m z]
    simp only [zetaCompactTriangularIntegrand, zetaTriangularValue, zetaUpperChange, zetaRawWeight,
      Bool.false_eq_true, ite_false]
    ring
  · have hpt : zetaIwasawaDualPoint F he K x = (x.1.1, h⁻¹ * p'.val⁻¹ * k) := by
      apply Prod.ext
      · rfl
      exact zetaIwasawaDualPoint_snd F he K x
    rw [show (if true then zetaIwasawaDualPoint F he K else zetaIwasawaPoint F he K) =
      zetaIwasawaDualPoint F he K from rfl, hpt]
    change Φ (↑(h⁻¹ * p'.val⁻¹ * k : Bˣ)) * smoothDualPairing σ (D x.1.1)
      (eval (parabolicUnits F he) τ v (k * (h⁻¹ * p'.val⁻¹ * k)⁻¹)) * pow (h⁻¹ * p'.val⁻¹ * k) = _
    rw [h₂, zetaCompactPairing_covariance F he K σ₁ σ₂ D v p' x.1, hb]
    simp only [pow, hbd, Units.val_mul, p', zetaParabolicPoint_inv_neg_add]
    change Φ ((h⁻¹).val * (m.val.val + (upperCornerMulEquiv F 1 m z).val) * k.val) *
      ((parabolicHalfModulus F he p' : ℂ) * zetaCompactPairing F he K σ₁ σ₂ D v x.1 a⁻¹) * _ = _
    rw [show parabolicHalfModulus F he p' = parabolicHalfModulus F he (zetaParabolicPoint F he m⁻¹ 0)
      from parabolicHalfModulus_zetaParabolicPoint_eq_zero F he m⁻¹ (-z)]
    simp only [zetaCompactTriangularIntegrand, zetaTriangularValue, zetaUpperChange, zetaRawWeight, ite_true]
    ring

variable [MeasurableSpace (he.Corner)ˣ] [BorelSpace (he.Corner)ˣ]
variable [MeasurableSpace (he.one_sub.Corner)ˣ] [BorelSpace (he.one_sub.Corner)ˣ]

/-- The compact kernel integral after the two changes of variables. Absolute
integrability in the triangular chart suffices for absolute integrability of the
original unit zeta integrand. -/
theorem integrable_integral_zetaCompactKernel (μ : Measure B) [μ.IsAddHaarMeasure]
    (hK : IsCompact (K : Set Bˣ)) (μG : Measure Bˣ) [SFinite μG] (μK : Measure K) [SFinite μK]
    (μD : Measure BlockUnits[he]) [SFinite μD] (ν : Measure Upper) [ν.IsAddHaarMeasure] [SFinite ν]
    (c : ℝ≥0∞) (hc : c ≠ 0) (hct : c ≠ ∞)
    (hD : IsLocallyConstant D)
    (hC : Continuous fun x : (K × K) × BlockUnits[he] => zetaCompactPairing F he K σ₁ σ₂ D v x.1 x.2)
    (hn : reducedDegree F B = reducedDegree F he.Corner + reducedDegree F he.one_sub.Corner)
    (dual : Bool) (Φ : SchwartzBruhat B) (s : ℂ)
    (ℓ : SmoothDual (idempotentInduced F he σ₁ σ₂))
    (hℓ : ∀ w : SmoothFunctions (parabolicUnits F he) τ, smoothDualPairing π ℓ w =
      ∫ k : K, smoothDualPairing σ (D k) (eval (parabolicUnits F he) τ w k.val) ∂μK)
    (hmap : ((μK.prod μK).prod (μD.prod ν)).map
      (if dual then zetaIwasawaDualPoint F he K else zetaIwasawaPoint F he K) = c • μK.prod μG) :
    let J (g : Bˣ) := Φ g.val * smoothDualPairing π ℓ (π (if dual then g⁻¹ else g) v) *
      (reducedNormAbs (F := F) g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B))
    let H (x : Chart[K, he]) := zetaCompactTriangularIntegrand F he K σ₁ σ₂ D v dual Φ x *
      zetaShiftedCornerWeight F he s x.2.1
    let ρ := (μK.prod μK).prod (μD.prod ν)
    Integrable H ρ → Integrable J μG ∧ (∫ g, J g ∂μG) = (c.toReal : ℂ)⁻¹ * (∫ x, H x ∂ρ) := by
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F B
  let : SecondCountableTopology Bˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology K := (IsEmbedding.subtypeVal (p := fun g => g ∈ K)).secondCountableTopology
  let : SecondCountableTopology he.Corner := secondCountableTopology_of_finiteDimensional F he.Corner
  let : SecondCountableTopology he.one_sub.Corner := secondCountableTopology_of_finiteDimensional F he.one_sub.Corner
  let : IsTopologicalRing he.Corner := IsModuleTopology.isTopologicalRing F he.Corner
  let : IsTopologicalRing he.one_sub.Corner := IsModuleTopology.isTopologicalRing F he.one_sub.Corner
  let : SecondCountableTopology (he.Corner)ˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := he.Corner)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (he.one_sub.Corner)ˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := he.one_sub.Corner)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Upper := secondCountableTopology_of_finiteDimensional F Upper
  let ρ := (μK.prod μK).prod (μD.prod ν)
  let T := if dual then zetaIwasawaDualPoint F he K else zetaIwasawaPoint F he K
  change ρ.map T = c • μK.prod μG at hmap
  let G := zetaCompactKernelIntegrand F he K σ₁ σ₂ D v dual Φ s
  let H := zetaCompactTriangularIntegrand F he K σ₁ σ₂ D v dual Φ
  have hG : Measurable G := (continuous_zetaCompactKernelIntegrand F he K σ₁ σ₂ D v hD dual Φ s).measurable
  have hH : Measurable H := (continuous_zetaCompactTriangularIntegrand F he K σ₁ σ₂ D v hC dual Φ).measurable
  have hT : Measurable T := by
    cases dual
    · exact (continuous_zetaIwasawaPoint F he K).measurable
    · exact (continuous_zetaIwasawaDualPoint F he K).measurable
  have hIc := integrable_integral_zetaUpperChange F he (μK.prod μK) μD ν dual s hn H hH
  change (Integrable _ ρ ↔ Integrable _ ρ) ∧ (∫ _, _ ∂ρ) = ∫ _, _ ∂ρ at hIc
  have hChange : G ∘ T = (fun x : Chart[K, he] =>
      H (x.1, (x.2.1, zetaUpperChange F he dual x.2.1 x.2.2)) * zetaRawWeight F he dual s x.2.1) :=
    funext (zetaCompactKernelIntegrand_chart F he K σ₁ σ₂ D v μ hK dual Φ s)
  dsimp only
  intro hi
  have hIT : Integrable (G ∘ T) ρ := by rw [hChange]; exact hIc.1.mpr hi
  have hIG := (integrable_map_measure (μ := ρ) (g := G) hG.aestronglyMeasurable hT.aemeasurable).mpr hIT
  rw [hmap, integrable_smul_measure hc hct] at hIG
  have hEval (g : Bˣ) : (∫ k : K, G (k, g) ∂μK) =
      Φ g.val * smoothDualPairing π ℓ (π (if dual then g⁻¹ else g) v) *
        (reducedNormAbs (F := F) g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B)) := by
    rw [hℓ]
    dsimp only [G, zetaCompactKernelIntegrand]
    rw [integral_mul_const, integral_const_mul]
    rfl
  have hm : (∫ x, G (T x) ∂ρ) = (c.toReal : ℂ) * (∫ p, G p ∂μK.prod μG) := by
    rw [← integral_map hT.aemeasurable hG.aestronglyMeasurable, hmap, integral_smul_measure,
      Complex.real_smul]
  have hc' : (c.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hc, hct⟩)
  constructor
  · exact hIG.integral_prod_right.congr (ae_of_all _ hEval)
  · simp only [← hEval, ← integral_prod_symm G hIG]
    rw [← hIc.2, ← show (∫ x, (G ∘ T) x ∂ρ) = _ from congrArg (fun f => ∫ x, f x ∂ρ) hChange]
    change (∫ z, G z ∂μK.prod μG) = (c.toReal : ℂ)⁻¹ * (∫ x, G (T x) ∂ρ)
    rw [hm, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]

end Kernel

end Langlands.GodementJacquet.SimpleAlgebra
