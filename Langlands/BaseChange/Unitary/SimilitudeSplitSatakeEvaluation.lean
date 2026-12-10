import Langlands.Global.Factors.GLPoleRegionTransport
import Langlands.BaseChange.Unitary.SimilitudeSplitBorelCycle
import Langlands.BaseChange.Unitary.SimilitudeSplitSatakeReduction
import Langlands.Representation.Unramified.RankOneSphericalIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockIwasawa

/-! # Evaluation of the split similitude Satake integrals -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology
open scoped NNReal

namespace Langlands.BaseChange.Unitary

open GeneralLinear Unramified RankinSelberg TwistedVanDijk Correspondence
open LocalFactor.PadicAbelian (integerRing integerRing_eq)
open Langlands.HarmonicAnalysis (SchwartzBruhat)

attribute [local instance high] generalLinearBorel SimilitudeModel.borelMeasurableSpace
attribute [local instance] generalLinear_borelSpace SimilitudeModel.borelSpace
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact

section Field

variable {p : ℕ} [Fact p.Prime] (K : PadicField p)

private theorem scalarGeneralLinear_det (a : K.Carrierˣ) :
    determinant (scalarGeneralLinearEquiv K.Carrier a) = a := by
  apply Units.ext
  change Matrix.det ((scalarGeneralLinearEquiv K.Carrier a).val) = a.val
  rw [Matrix.det_fin_one]
  rfl

private theorem rankOneSection (z : ℂˣ) (x : GeneralLinear 1 K.Carrier) :
    sphericalPrincipalSeriesSection K (fun _ : Fin 1 => z) x =
      (character K z (determinant x) : ℂ) := by
  obtain ⟨a, rfl⟩ := (scalarGeneralLinearEquiv K.Carrier).surjective x
  let m := BlockShape.singletonLevi K.Carrier (n := 1) (fun _ => a)
  let b := parabolicProduct (borelShape 0) (m, 1)
  have hb : b.val = scalarGeneralLinearEquiv K.Carrier a := by
    change (BlockShape.singletons 1).leviEmbedding K.Carrier m * 1 = _
    rw [mul_one]
    apply Units.ext
    rw [BlockShape.leviEmbedding_singletonLevi_val]
    ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    rw [Matrix.diagonal_apply_eq]
    rfl
  have hm : (m (0 : Fin 1)) = scalarGeneralLinearEquiv K.Carrier a := by
    apply Units.ext
    ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    simp [m, Matrix.scalar_apply]
    rfl
  have hδ : K.canonicalTopologicalData.leviModulus (BlockShape.singletons 1) m = 1 := by
    rw [K.canonicalTopologicalData.leviModulus_singletonLevi, Fin.prod_univ_one]
    have hs : Finset.univ.filter (fun j : Fin 1 => 0 < j) = ∅ := by
      ext j
      have hj : j = 0 := Subsingleton.elim _ _
      simp [hj]
    rw [hs, Finset.prod_empty]
  rw [← hb, sphericalPrincipalSeriesSection_parabolicProduct]
  change ((K.canonicalTopologicalData.leviHalfModulus (BlockShape.singletons 1) m : ℂˣ) : ℂ) *
    (∏ i : Fin 1, (character K z (determinant (m i)) : ℂ)) =
      (character K z (determinant b.val) : ℂ)
  simp only [PadicField.TopologicalData.leviHalfModulus_apply,
    hδ, Units.val_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one, one_mul,
    Fin.prod_univ_one, hm, hb]

variable (T : K.TopologicalData)

private def suppliedModulus {n : ℕ} (B : BlockShape n) (m : B.Levi K.Carrier) : ℝ≥0 :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  mulEquivHaarChar (unipotentConj B m)

private theorem suppliedModulus_eq {n : ℕ} (B : BlockShape n) (m : B.Levi K.Carrier) :
    suppliedModulus K T B m = (K.canonicalTopologicalData.leviModulus B m : ℝ≥0) := by
  rw [T.eq_canonicalTopologicalData]
  exact mulEquivHaarChar_unipotentConj K B m

private theorem sphericalHaar_eq_integral (r : ℕ) :
    sphericalHaar K r = suppliedIntegralLinearHaar K.canonicalTopologicalData (r + 1) := by
  let S := K.canonicalTopologicalData
  let := S.topology
  let := S.valuativeRel
  let := S.localField
  let := S.fieldT2
  let J := GeneralLinearGroup.integralOpenSubgroup (Fin (r + 1)) S.toLocalFieldData.Integers
    S.toLocalFieldData.isOpen_integers
  have hJ : sphericalOpenSubgroup K r = J := by
    apply OpenSubgroup.toSubgroup_injective
    exact sphericalOpenSubgroup_eq_integralGL K r
  change normalizedCompactOpenHaar (sphericalOpenSubgroup K r) _ =
    normalizedCompactOpenHaar J _
  congr 1

private def FieldBorelIntegral {r : ℕ} (z : Fin (r + 1) → ℂˣ)
    (ω : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ) (f : SphericalHeckeAlgebra K r) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  let B := borelShape r
  let μ := (orbitalDescentLeviHaar K.Carrier B).prod (orbitalDescentRadicalHaar (E := K.Carrier) B)
  let g (x : B.Levi K.Carrier × B.unipotentSubgroup K.Carrier) :=
    sphericalValue r f (parabolicProduct B x).val * sphericalBorelWeight K z x.1
  Integrable g μ ∧ ω f = ∫ x, g x ∂μ

private theorem fieldBorelIntegral {r : ℕ} (z : Fin (r + 1) → ℂˣ)
    (ω : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ) (hω : IsSatakeCharacter K r (Eigenvalues.ofTuple z) ω)
    (f : SphericalHeckeAlgebra K r) : FieldBorelIntegral K T z ω f := by
  rw [T.eq_canonicalTopologicalData]
  let h := sphericalBorelIntegral K z ω hω f
  let B := borelShape r
  let g (x : B.Levi K.Carrier × B.unipotentSubgroup K.Carrier) :=
    sphericalValue r f (parabolicProduct B x).val * sphericalBorelWeight K z x.1
  let μ := (orbitalDescentLeviHaar K.Carrier B).prod (orbitalDescentRadicalHaar (E := K.Carrier) B)
  have hg : Integrable g μ := h.1
  refine ⟨hg, h.2.trans ?_⟩
  change _ = ∫ x, g x ∂μ
  rw [integral_prod g hg]
  simp only [g, integral_mul_const]
  rfl

private def FieldMultiplierIntegral (z : ℂˣ) (ω : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ)
    (f : SphericalHeckeAlgebra K 0) : Prop :=
  letI := T.topology
  let μ := suppliedIntegralLinearHaar T 1
  let g (x : GeneralLinear 1 K.Carrier) :=
    sphericalValue 0 f x * (character K z (determinant x) : ℂ)
  Integrable g μ ∧ ω f = ∫ x, g x ∂μ

private theorem fieldMultiplierIntegral (z : ℂˣ) (ω : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ)
    (hω : IsSatakeCharacter K 0 (Eigenvalues.ofTuple (fun _ => z)) ω) (f : SphericalHeckeAlgebra K 0) :
    FieldMultiplierIntegral K T z ω f := by
  rw [T.eq_canonicalTopologicalData]
  unfold FieldMultiplierIntegral
  rw [← sphericalHaar_eq_integral K 0]
  refine ⟨?_, ?_⟩
  · refine (integrable_mul_sphericalPrincipalSeriesSection K (fun _ => z) f).congr
      (Filter.Eventually.of_forall fun x => ?_)
    exact congrArg (fun c => sphericalValue 0 f x * c) (rankOneSection K z x)
  · refine (satakeCharacter_eq_integral_sphericalPrincipalSeriesSection K _ ω hω f).trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (fun c => sphericalValue 0 f x * c) (rankOneSection K z x))

end Field

section ProductIntegral

private theorem satakeTransform_eq_weightedIntegral {S : Type*} [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [T2Space S] {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
    {M U : Type*} [MeasurableSpace M] [MeasurableSpace U] (μ : Measure M) (ν : Measure U)
    [SigmaFinite μ] [SigmaFinite ν] (eM : C.T ≃ᵐ M) (eU : C.N ≃ᵐ U)
    (hμ : C.torusHaar = Measure.map eM.symm μ) (hν : C.radicalHaar = Measure.map eU.symm ν)
    (f : SchwartzBruhat C.G) (χ : C.T →* ℂˣ) (g : M × U → ℂ) (hg : Integrable g (μ.prod ν))
    (he : ∀ t u, f (t.val * u.val) * ((χ t : ℂ) * (Real.sqrt (C.borelModulus t) : ℝ)) =
      g (eM t, eU u)) :
    C.satakeTransform f χ = ∫ x, g x ∂(μ.prod ν) := by
  have hinner (m : M) :
      (∫ u : C.N, f ((eM.symm m).val * u.val) ∂C.radicalHaar) *
          (χ (eM.symm m) : ℂ) * (Real.sqrt (C.borelModulus (eM.symm m)) : ℝ) =
        ∫ u : U, g (m, u) ∂ν := by
    rw [mul_assoc, ← integral_mul_const, hν, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      simpa only [eM.apply_symm_apply, eU.apply_symm_apply] using he (eM.symm m) (eU.symm u)
  unfold SimilitudeModel.satakeTransform
  rw [hμ, integral_map_equiv, integral_prod g hg]
  exact integral_congr_ae (Filter.Eventually.of_forall hinner)

private theorem sumTensorIntegral {M U V : Type*}
    [MeasurableSpace M] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure M) (ν : Measure U) (η : Measure V)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite η]
    {m : ℕ} (c : Fin m → ℂ) (g : Fin m → M × U → ℂ) (h : Fin m → V → ℂ)
    (hg : ∀ i, Integrable (g i) (μ.prod ν)) (hh : ∀ i, Integrable (h i) η) :
    let f (x : (M × V) × U) := ∑ i, c i * (g i (x.1.1, x.2) * h i x.1.2)
    Integrable f ((μ.prod η).prod ν) ∧
      ∫ x, f x ∂((μ.prod η).prod ν) =
        ∑ i, c i * ((∫ x, g i x ∂(μ.prod ν)) * ∫ v, h i v ∂η) := by
  let e : (M × V) × U ≃ᵐ (M × U) × V :=
    MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl M).prodCongr
      MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)
  have he : MeasurePreserving e ((μ.prod η).prod ν) ((μ.prod ν).prod η) :=
    ((measurePreserving_prodAssoc μ ν η).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := η) (ν := ν))).comp
        (measurePreserving_prodAssoc μ η ν))
  let b (i : Fin m) (x : (M × U) × V) := c i * (g i x.1 * h i x.2)
  have hb (i : Fin m) : Integrable (b i) ((μ.prod ν).prod η) :=
    ((hg i).mul_prod (hh i)).const_mul _
  have hsum : Integrable (fun x => ∑ i, b i x) ((μ.prod ν).prod η) :=
    integrable_finsetSum _ (fun i _ => hb i)
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mpr hsum, ?_⟩
  change ∫ x, (∑ i, b i (e x)) ∂((μ.prod η).prod ν) = _
  calc
    _ = ∫ x, (∑ i, b i x) ∂((μ.prod ν).prod η) :=
      he.integral_comp e.measurableEmbedding _
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hb i)]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [b, integral_const_mul, integral_prod_mul]

private theorem cycleProductIntegral {J M U : Type*} [Fintype J]
    [MeasurableSpace M] [MeasurableSpace U]
    (μ : Measure M) (ν : Measure U) [SigmaFinite μ] [SigmaFinite ν]
    (g : J → M × U → ℂ) (hg : ∀ j, Integrable (g j) (μ.prod ν)) :
    let f (x : (J → M) × (J → U)) := ∏ j, g j (x.1 j, x.2 j)
    let μprod := (Measure.pi fun _ : J => μ).prod (Measure.pi fun _ : J => ν)
    Integrable f μprod ∧ ∫ x, f x ∂μprod = ∏ j, ∫ y, g j y ∂(μ.prod ν) := by
  let e := NormalizedIntertwining.Archimedean.piProdEquiv (fun _ : J => M) (fun _ : J => U)
  have he := (NormalizedIntertwining.Archimedean.measurePreserving_piProdEquiv
    (fun _ : J => μ) (fun _ : J => ν)).symm e
  have hprod : Integrable (fun v : J → M × U => ∏ j, g j (v j))
      (Measure.pi fun _ : J => μ.prod ν) :=
    Integrable.fintype_prod_dep (f := g) hg
  refine ⟨(he.integrable_comp_emb e.symm.measurableEmbedding).mpr hprod, ?_⟩
  calc
    _ = ∫ v : J → M × U, (∏ j, g j (v j)) ∂(Measure.pi fun _ : J => μ.prod ν) :=
      he.integral_comp e.symm.measurableEmbedding _
    _ = _ := integral_fintype_prod_eq_prod g

end ProductIntegral

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (D : UnramifiedSimilitudeDatum F (r + 1))
  (P : D.base.SplitCoefficients) (A : D.extension.Cycle D.generator D.degree)

local notation "K" => CharZeroLocalField.padicField F
local notation "L" => A.fieldPadic
local notation "TK" => CharZeroLocalField.topologicalData F
local notation "TL" => A.fieldPadicData
local notation "B" => BlockShape.singletons (r + 1)
local notation "J" => Fin (A.lengthPred + 1)

private theorem scalarUnramified_eq_one (z : ℂˣ) (x : Fˣ)
    (hx : x ∈ (TK).toLocalFieldData.Integers.toSubmonoid.units) :
    (K).canonicalTopologicalData.unramifiedCharacter z x = 1 := by
  have hx' : x ∈ (K).canonicalTopologicalData.Integers.toSubmonoid.units := by
    rw [← (TK).eq_canonicalTopologicalData]
    exact hx
  let a : (K).Carrierˣ := x
  let O : Subring (K).Carrier := (K).canonicalTopologicalData.Integers
  have hu := (Submonoid.mem_units_iff O.toSubmonoid a).mp hx'
  have hv : a.val ∈ integerRing (K).canonicalTopologicalData := by
    rw [integerRing_eq]
    exact hu.1
  have hi : (a⁻¹).val ∈ integerRing (K).canonicalTopologicalData := by
    rw [integerRing_eq]
    exact hu.2
  have h₁ := (mem_integerRing_iff_nonneg_order (K).canonicalTopologicalData a.ne_zero).mp hv
  have h₂ := (mem_integerRing_iff_nonneg_order (K).canonicalTopologicalData
    (a⁻¹).ne_zero).mp hi
  rw [Units.val_inv_eq_inv_val, (K).canonicalTopologicalData.ord_inv] at h₂
  have ho : (K).canonicalTopologicalData.ord a.val = 0 := by omega
  change z ^ (K).canonicalTopologicalData.ord a.val = 1
  rw [ho, zpow_zero]

include P in
set_option maxHeartbeats 800000 in
/-- The unramified character of the split torus specified by the two general linear
Satake parameters. -/
def splitTorusCharacter (z : Fin (r + 1) → ℂˣ) (w : ℂˣ) : D.base.UnramifiedCharacter := by
  let ψ : ℂˣ → Fˣ →* ℂˣ := (K).canonicalTopologicalData.unramifiedCharacter
  let f (t : D.base.T) := (∏ i, ψ (z i) ((P.torusEquiv t).1 i)) * ψ w (P.torusEquiv t).2
  let χ : D.base.T →* ℂˣ :=
    { toFun := f
      map_one' := by
        dsimp only [f]
        rw [map_one]
        change (∏ i, ψ (z i) 1) * ψ w 1 = 1
        simp only [map_one, Finset.prod_const_one, mul_one]
      map_mul' := fun t s => by
        dsimp only [f]
        have hm : P.torusEquiv (t * s) = P.torusEquiv t * P.torusEquiv s :=
          P.torusEquiv.toMulEquiv.map_mul t s
        rw [hm]
        change (∏ i, ψ (z i) ((P.torusEquiv t).1 i * (P.torusEquiv s).1 i)) *
          ψ w ((P.torusEquiv t).2 * (P.torusEquiv s).2) = _
        simp only [map_mul, Finset.prod_mul_distrib]
        ac_rfl }
  refine ⟨χ, fun t ht => ?_⟩
  have h := (P.torusEquiv_mem_level_iff (TK).toLocalFieldData.Integers
    (HasCompactPowers.iff_mem_integers (TK).toLocalFieldData) t).mp ht
  change (∏ i, ψ (z i) ((P.torusEquiv t).1 i)) * ψ w (P.torusEquiv t).2 = 1
  have hw : ψ w (P.torusEquiv t).2 = 1 := scalarUnramified_eq_one w _ h.2
  rw [hw, mul_one]
  exact Finset.prod_eq_one fun i _ => scalarUnramified_eq_one (z i) _ (h.1 i)

private theorem splitTorusCharacter_apply (z : Fin (r + 1) → ℂˣ) (w : ℂˣ) (t : D.base.T) :
    (D.splitTorusCharacter P z w).val t =
      (∏ i, character K (z i) ((P.torusEquiv t).1 i)) * character K w (P.torusEquiv t).2 :=
  rfl

private theorem base_borelModulus (t : D.base.T) :
    D.base.borelModulus t =
      ((K).canonicalTopologicalData.leviModulus B (P.torusLeviEquiv t).1 : ℝ≥0) := by
  let e := P.radicalLeviEquiv
  let : LocallyCompactSpace D.base.N := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let b := unipotentConj B (P.torusLeviEquiv t).1
  have h : e.symm.trans ((D.base.torusConj t).trans e) = b := by
    apply ContinuousMulEquiv.ext
    intro u
    apply Subtype.ext
    change (P.radicalLeviEquiv (D.base.torusConj t (e.symm u))).val = (b u).val
    rw [P.radicalLeviEquiv_torusConj_val]
    change (B).leviEmbedding F (P.torusLeviEquiv t).1 * (e (e.symm u)).val * _ = _
    rw [e.apply_symm_apply]
    rfl
  change mulEquivHaarChar (D.base.torusConj t) = _
  rw [← mulEquivHaarChar_conj e, h]
  exact suppliedModulus_eq K TK B _

private theorem base_weight (z : Fin (r + 1) → ℂˣ) (w : ℂˣ) (t : D.base.T) :
    ((D.splitTorusCharacter P z w).val t : ℂ) * (Real.sqrt (D.base.borelModulus t) : ℝ) =
      sphericalBorelWeight K z (P.torusLeviEquiv t).1 *
        (character K w (determinant (P.torusLeviEquiv t).2) : ℂ) := by
  let m : (B).Levi (K).Carrier := (P.torusLeviEquiv t).1
  let y : GeneralLinear 1 (K).Carrier := (P.torusLeviEquiv t).2
  have hdet (i : Fin (r + 1)) : determinant (m i) = (P.torusEquiv t).1 i :=
    scalarGeneralLinear_det K _
  have hy : determinant y = (P.torusEquiv t).2 := scalarGeneralLinear_det K _
  change _ = ((K).canonicalTopologicalData.leviHalfModulus B m : ℂ) *
    (∏ i, (character K (z i) (determinant (m i)) : ℂ)) * (character K w (determinant y) : ℂ)
  rw [D.splitTorusCharacter_apply P, D.base_borelModulus P, Units.val_mul, Units.coe_prod]
  simp only [PadicField.TopologicalData.leviHalfModulus_apply, Real.coe_sqrt, hdet, hy]
  ac_rfl

set_option maxHeartbeats 1500000 in
private theorem upper_weight (z : Fin (r + 1) → ℂˣ) (w : ℂˣ) (t : D.upper.T) :
    ((D.splitTorusCharacter P z w).val (D.torusNorm t) : ℂ) * (Real.sqrt (D.upper.borelModulus t) : ℝ) =
      (∏ j : J, sphericalBorelWeight L (fun i => z i ^ A.fieldDegree)
        ((A.torusLeviCycleEquiv (D.upperSplitCoefficients P) t).1 j)) *
        ∏ j : J, (character L (w ^ A.fieldDegree)
          (determinant ((A.torusLeviCycleEquiv (D.upperSplitCoefficients P) t).2 j)) : ℂ) := by
  let Q := D.upperSplitCoefficients P
  let m (j : J) : (B).Levi (L).Carrier := (A.torusLeviCycleEquiv Q t).1 j
  let y (j : J) : GeneralLinear 1 (L).Carrier := (A.torusLeviCycleEquiv Q t).2 j
  let δ (j : J) := ((L).canonicalTopologicalData.leviModulus B (m j) : ℝ≥0)
  have hm (j : J) (i : Fin (r + 1)) :
      determinant (m j i) = A.unitCoordinate j ((Q.torusEquiv t).1 i) :=
    A.determinant_torusLeviCycleEquiv_fst Q t j i
  have hy (j : J) : determinant (y j) = A.unitCoordinate j (Q.torusEquiv t).2 :=
    A.determinant_torusLeviCycleEquiv_snd Q t j
  have hδ' : D.upper.borelModulus t = ∏ j, δ j := by
    rw [A.borelModulus_eq_cycle Q]
    exact Finset.prod_congr rfl fun j _ => suppliedModulus_eq L TL B (m j)
  change _ = (∏ j : J, ((L).canonicalTopologicalData.leviHalfModulus B (m j) : ℂ) *
    (∏ i : Fin (r + 1), (character L (z i ^ A.fieldDegree) (determinant (m j i)) : ℂ))) *
      ∏ j : J, (character L (w ^ A.fieldDegree) (determinant (y j)) : ℂ)
  rw [D.splitTorusCharacter_apply P, D.torusEquiv_torusNorm P, hδ']
  simp only [D.character_scalarNorm A, Units.val_mul, Units.coe_prod, NNReal.coe_prod,
    Real.sqrt_prod _ (fun j _ => NNReal.coe_nonneg (δ j)), Complex.ofReal_prod,
    PadicField.TopologicalData.leviHalfModulus_apply, Real.coe_sqrt, hm, hy]
  rw [Finset.prod_comm, Finset.prod_mul_distrib]
  ac_rfl

set_option maxHeartbeats 1500000 in
private theorem base_evaluation (z : Fin (r + 1) → ℂˣ) (w : ℂˣ)
    (ω : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ) (υ : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ)
    (hω : IsSatakeCharacter K r (Eigenvalues.ofTuple z) ω)
    (hυ : IsSatakeCharacter K 0 (Eigenvalues.ofTuple (fun _ => w)) υ)
    (f : SchwartzBruhat D.base.G) {m : ℕ} (c : Fin m → ℂ)
    (a : Fin m → SphericalHeckeAlgebra K r) (b : Fin m → SphericalHeckeAlgebra K 0)
    (hf : ∀ x, f x = ∑ i, c i * (sphericalValue r (a i) (P.groupLinearEquiv x).1 *
      sphericalValue 0 (b i) (P.groupLinearEquiv x).2)) :
    D.base.satakeTransform f (D.splitTorusCharacter P z w).val =
      ∑ i, c i * (ω (a i) * υ (b i)) := by
  let M := (B).Levi F
  let U := (B).unipotentSubgroup F
  let V := GeneralLinear 1 F
  let μ : Measure M := orbitalDescentLeviHaar F B
  let ν : Measure U := orbitalDescentRadicalHaar (E := F) B
  let Fdata := LocalFieldData.ofInstances F
  let η : Measure V := integralLinearHaar (topology := ‹TopologicalSpace F›)
    Fdata.Integers Fdata.isOpen_integers Fdata.isCompact_integers
  let : BorelSpace M := Pi.borelSpace
  let : SigmaFinite μ := by dsimp [μ, orbitalDescentLeviHaar]; infer_instance
  let : ν.IsHaarMeasure := orbitalDescentRadicalHaar_isHaarMeasure B
  let : SigmaFinite ν := inferInstance
  let : SigmaFinite η := by
    dsimp [η, integralLinearHaar, normalizedCompactOpenHaar]
    infer_instance
  let eT : D.base.T ≃ᵐ M × V := P.torusLeviEquiv.toHomeomorph.toMeasurableEquiv
  let eN : D.base.N ≃ᵐ U := P.radicalLeviEquiv.toHomeomorph.toMeasurableEquiv
  let g (i : Fin m) (x : M × U) :=
    sphericalValue r (a i) (parabolicProduct B x).val * sphericalBorelWeight K z x.1
  let h (i : Fin m) (v : V) := sphericalValue 0 (b i) v * (character K w (determinant v) : ℂ)
  have hg (i : Fin m) : Integrable (g i) (μ.prod ν) ∧ ω (a i) = ∫ x, g i x ∂(μ.prod ν) :=
    fieldBorelIntegral K TK z ω hω (a i)
  have hh (i : Fin m) : Integrable (h i) η ∧ υ (b i) = ∫ v, h i v ∂η :=
    fieldMultiplierIntegral K TK w υ hυ (b i)
  have hsum := sumTensorIntegral μ ν η c g h (fun i => (hg i).1) (fun i => (hh i).1)
  refine (satakeTransform_eq_weightedIntegral D.base (μ.prod η) ν eT eN
    P.torusHaar_eq_field P.radicalHaar_eq_field f (D.splitTorusCharacter P z w).val _ hsum.1 ?_).trans
      (hsum.2.trans ?_)
  · intro t u
    let mT : M × V := P.torusLeviEquiv t
    let nU : U := P.radicalLeviEquiv u
    have hmap : P.groupLinearEquiv (t.val * u.val) =
        P.groupLinearEquiv t.val * P.groupLinearEquiv u.val :=
      P.groupLinearEquiv.toMulEquiv.map_mul t.val u.val
    have htu : P.groupLinearEquiv (t.val * u.val) = ((parabolicProduct B (mT.1, nU)).val, mT.2) := by
      rw [hmap, P.groupLinearEquiv_torus, P.groupLinearEquiv_radical]
      change ((B).leviEmbedding F mT.1 * nU.val, mT.2 * 1) = _
      rw [mul_one]
      rfl
    change _ = ∑ i, c i * (g i (mT.1, nU) * h i mT.2)
    rw [hf, htu, D.base_weight P, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [g, h, mT, nU]
      ac_rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [← (hg i).2, ← (hh i).2]

set_option maxHeartbeats 2000000 in
private theorem upper_evaluation (z : Fin (r + 1) → ℂˣ) (w : ℂˣ)
    (ω : SphericalHeckeAlgebra L r →ₐ[ℂ] ℂ) (υ : SphericalHeckeAlgebra L 0 →ₐ[ℂ] ℂ)
    (hω : IsSatakeCharacter L r (Eigenvalues.ofTuple (fun i => z i ^ A.fieldDegree)) ω)
    (hυ : IsSatakeCharacter L 0 (Eigenvalues.ofTuple (fun _ => w ^ A.fieldDegree)) υ)
    (φ : SchwartzBruhat D.upper.G) {m : ℕ} (c : Fin m → ℂ) (s : Fin m → SplitSphericalTensor D A)
    (hφ : ∀ x, φ x = ∑ i, c i * (s i).toConcordant.upperFunction P x) :
    D.upper.satakeTransform φ ((D.splitTorusCharacter P z w).val.comp D.torusNorm) =
      ∑ i, c i * ((∏ j, ω ((s i).linear j)) * ∏ j, υ ((s i).multiplier j)) := by
  let R := D.extension.B A.index
  let M := (B).Levi R
  let U := (B).unipotentSubgroup R
  let V := GeneralLinear 1 R
  let Q := D.upperSplitCoefficients P
  let μ : Measure M := orbitalDescentLeviHaar R B
  let ν : Measure U := orbitalDescentRadicalHaar (E := R) B
  let Rdata := D.extension.localData A.index
  let : T2Space R := Rdata.fieldT2
  let η : Measure V := integralLinearHaar (topology := inferInstanceAs (TopologicalSpace R))
    Rdata.Integers Rdata.isOpen_integers Rdata.isCompact_integers
  let : BorelSpace M := Pi.borelSpace
  let : SigmaFinite μ := by dsimp [μ, orbitalDescentLeviHaar]; infer_instance
  let : ν.IsHaarMeasure := orbitalDescentRadicalHaar_isHaarMeasure B
  let : SigmaFinite ν := inferInstance
  let : SigmaFinite η := by dsimp [η, integralLinearHaar, normalizedCompactOpenHaar]; infer_instance
  let μJ := Measure.pi fun _ : J => μ
  let νJ := Measure.pi fun _ : J => ν
  let ηJ := Measure.pi fun _ : J => η
  let : SigmaFinite μJ := inferInstanceAs (SigmaFinite (Measure.pi fun _ : J => μ))
  let : SigmaFinite νJ := inferInstanceAs (SigmaFinite (Measure.pi fun _ : J => ν))
  let : SigmaFinite ηJ := inferInstanceAs (SigmaFinite (Measure.pi fun _ : J => η))
  let eT : D.upper.T ≃ᵐ (J → M) × (J → V) :=
    (A.torusLeviCycleEquiv Q).toHomeomorph.toMeasurableEquiv
  let eN : D.upper.N ≃ᵐ (J → U) := (A.radicalLeviCycleEquiv Q).toHomeomorph.toMeasurableEquiv
  let g (i : Fin m) (j : J) (x : M × U) :=
    sphericalValue r ((s i).linear j) (parabolicProduct B x).val *
      sphericalBorelWeight L (fun k => z k ^ A.fieldDegree) x.1
  let h (i : Fin m) (j : J) (v : V) :=
    sphericalValue 0 ((s i).multiplier j) v * (character L (w ^ A.fieldDegree) (determinant v) : ℂ)
  let gJ (i : Fin m) (x : (J → M) × (J → U)) := ∏ j, g i j (x.1 j, x.2 j)
  let hJ (i : Fin m) (v : J → V) := ∏ j, h i j (v j)
  have hg (i : Fin m) (j : J) :
      Integrable (g i j) (μ.prod ν) ∧ ω ((s i).linear j) = ∫ x, g i j x ∂(μ.prod ν) :=
    fieldBorelIntegral L TL _ ω hω ((s i).linear j)
  have hh (i : Fin m) (j : J) :
      Integrable (h i j) η ∧ υ ((s i).multiplier j) = ∫ v, h i j v ∂η :=
    fieldMultiplierIntegral L TL _ υ hυ ((s i).multiplier j)
  have hgJ (i : Fin m) :
      Integrable (gJ i) (μJ.prod νJ) ∧
        ∫ x, gJ i x ∂(μJ.prod νJ) = ∏ j, ω ((s i).linear j) := by
    have hi := cycleProductIntegral μ ν (g i) (fun j => (hg i j).1)
    exact ⟨hi.1, hi.2.trans (Finset.prod_congr rfl fun j _ => (hg i j).2.symm)⟩
  have hhJ (i : Fin m) : Integrable (hJ i) ηJ ∧ ∫ v, hJ i v ∂ηJ = ∏ j, υ ((s i).multiplier j) := by
    refine ⟨Integrable.fintype_prod_dep (f := h i) (fun j => (hh i j).1), ?_⟩
    exact (integral_fintype_prod_eq_prod (h i)).trans
      (Finset.prod_congr rfl fun j _ => (hh i j).2.symm)
  have hsum := sumTensorIntegral μJ νJ ηJ c gJ hJ (fun i => (hgJ i).1) (fun i => (hhJ i).1)
  refine (satakeTransform_eq_weightedIntegral D.upper (μJ.prod ηJ) νJ eT eN
    (A.torusHaar_eq_cycle Q) (A.radicalHaar_eq_cycle Q) φ
    ((D.splitTorusCharacter P z w).val.comp D.torusNorm) _ hsum.1 ?_).trans (hsum.2.trans ?_)
  · intro t u
    let mT : (J → M) × (J → V) := A.torusLeviCycleEquiv Q t
    let nU : J → U := A.radicalLeviCycleEquiv Q u
    have hmap : Q.groupLinearEquiv (t.val * u.val) =
        Q.groupLinearEquiv t.val * Q.groupLinearEquiv u.val :=
      Q.groupLinearEquiv.toMulEquiv.map_mul t.val u.val
    have hmap₁ : (Q.groupLinearEquiv (t.val * u.val)).1 =
        (Q.groupLinearEquiv t.val).1 * (Q.groupLinearEquiv u.val).1 :=
      congrArg (fun x : GeneralLinear (r + 1) D.extension.L × GeneralLinear 1 D.extension.L => x.1) hmap
    have hmap₂ : (Q.groupLinearEquiv (t.val * u.val)).2 = (Q.groupLinearEquiv t.val).2 := by
      have hu := congrArg (fun x : GeneralLinear (r + 1) D.extension.L × GeneralLinear 1 D.extension.L =>
        x.2) (Q.groupLinearEquiv_radical u)
      rw [hmap, Prod.snd_mul, hu, mul_one]
    have htu₁ (j : J) : A.linearCoordinates (r + 1) (Q.groupLinearEquiv (t.val * u.val)).1 j =
        (parabolicProduct B (mT.1 j, nU j)).val := by
      rw [hmap₁, map_mul, Pi.mul_apply, A.linearCoordinates_groupLinearEquiv_torus_fst Q]
      rfl
    have htu₂ (j : J) : A.linearCoordinates 1 (Q.groupLinearEquiv (t.val * u.val)).2 j = mT.2 j := by
      rw [hmap₂]
      rfl
    have htest (i : Fin m) : (s i).toConcordant.upperFunction P (t.val * u.val) =
        (∏ j, sphericalValue r ((s i).linear j) (parabolicProduct B (mT.1 j, nU j)).val) *
          ∏ j, sphericalValue 0 ((s i).multiplier j) (mT.2 j) := by
      refine ((s i).toConcordant_upperFunction P (t.val * u.val)).trans ?_
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ => congrArg (sphericalValue r ((s i).linear j)) (htu₁ j))
        (Finset.prod_congr rfl fun j _ => congrArg (sphericalValue 0 ((s i).multiplier j)) (htu₂ j))
    change (φ (t.val * u.val) * (((D.splitTorusCharacter P z w).val (D.torusNorm t) : ℂ) *
      (Real.sqrt (D.upper.borelModulus t) : ℝ))) = ∑ i, c i * (gJ i (mT.1, nU) * hJ i mT.2)
    rw [hφ, D.upper_weight P A, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [htest, gJ, hJ, g, h, Finset.prod_mul_distrib]
      ac_rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [(hgJ i).2, (hhJ i).2]

/-- The normalized split Borel integrals on spherical tensor sums are products of the
general linear Satake evaluations, with field-degree powers in the upper cycle. -/
theorem splitSatakeComparison : D.SplitSatakeComparison P A := by
  intro z w ω υ ωL υL hω hυ hωL hυL
  obtain ⟨a, rfl⟩ := Eigenvalues.ofTuple_surjective (r + 1) z
  obtain ⟨b, rfl⟩ := Eigenvalues.ofTuple_surjective 1 w
  let b₀ := b 0
  have hb : b = fun _ => b₀ := funext fun i => congrArg b (Subsingleton.elim i (0 : Fin 1))
  rw [hb] at hυ hυL
  simp only [Eigenvalues.power_ofTuple] at hωL hυL
  refine ⟨D.splitTorusCharacter P a b₀, ?_, ?_⟩
  · intro f m c a' b' hf
    exact D.base_evaluation P a b₀ ω υ hω hυ f c a' b' hf
  · intro φ m c s hφ
    exact D.upper_evaluation P A a b₀ ωL υL hωL hυL φ c s hφ

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
