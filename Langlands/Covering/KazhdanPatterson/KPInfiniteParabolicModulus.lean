import Langlands.Covering.KazhdanPatterson.KPInfiniteRadicalHaar
import Langlands.Covering.KazhdanPatterson.KPCompactBlockModel
import Langlands.Analysis.Local.ProductModularCharacter

/-! # The modular character of an infinite adelic block parabolic -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal
open MeasureTheory MeasureTheory.Measure NumberField

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicBlockDeterminantCharacter
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.RestrictedTensor

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)

local notation "R" => InfiniteAdeles K
local notation "U" => B.unipotentRadical (InfiniteAdeles K)
local notation "M" => B.Levi (InfiniteAdeles K)
local notation "Q" => B.parabolic (InfiniteAdeles K)

private local instance (k : ℕ) : SecondCountableTopology (InfiniteAdelicGL K k) :=
  infiniteGL_secondCountableTopology K k
private local instance : SecondCountableTopology M :=
  inferInstanceAs (SecondCountableTopology (∀ i, InfiniteAdelicGL K (B.size i)))
private local instance : LocallyCompactSpace M :=
  inferInstanceAs (LocallyCompactSpace (∀ i, InfiniteAdelicGL K (B.size i)))
private local instance : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology _
private local instance : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
private local instance : LocallyCompactSpace Q := B.parabolicLocallyCompactSpace R
private local instance : LocallyCompactSpace U := B.unipotentRadicalLocallyCompactSpace R
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace Q := borel _
private local instance : BorelSpace Q := ⟨rfl⟩
private local instance : MeasurableSpace U := borel _
private local instance : BorelSpace U := ⟨rfl⟩

/-- Multiplication in the order Levi, radical. -/
def kpInfiniteLeviRadical : M × U ≃ₜ Q :=
  (((Homeomorph.inv M).prodCongr (Homeomorph.inv U)).trans
    (Homeomorph.prodComm M U)).trans ((B.decompositionHomeomorph R).symm.trans (Homeomorph.inv Q))

omit [NumberField K] in
theorem kpInfiniteLeviRadical_apply (x : M × U) :
    kpInfiniteLeviRadical K B x = B.leviInParabolic R x.1 * x.2.val := by
  change ((x.2⁻¹ : U).val * B.leviInParabolic R x.1⁻¹)⁻¹ = _
  rw [mul_inv_rev, map_inv, inv_inv, Subgroup.coe_inv, inv_inv]

private def shift (q x : M × U) : M × U :=
  (q.1 * x.1, B.leviAction R x.1⁻¹ q.2 * x.2)

omit [NumberField K] in
private theorem shift_mul (q x : M × U) :
    kpInfiniteLeviRadical K B (shift K B q x) =
      kpInfiniteLeviRadical K B q * kpInfiniteLeviRadical K B x := by
  have hAct : (B.leviAction R x.1⁻¹ q.2).val =
      B.leviInParabolic R x.1⁻¹ * q.2.val * (B.leviInParabolic R x.1⁻¹)⁻¹ := rfl
  simp only [kpInfiniteLeviRadical_apply, shift, map_mul, Subgroup.coe_mul]
  rw [hAct, map_inv, inv_inv]
  group

private theorem prodHaar (μ : Measure M) (ν : Measure U) [μ.IsHaarMeasure] [ν.IsHaarMeasure] :
    ((μ.prod ν).map (kpInfiniteLeviRadical K B)).IsHaarMeasure := by
  let e := kpInfiniteLeviRadical K B
  let σ := (μ.prod ν).map e
  let : IsFiniteMeasureOnCompacts σ := IsFiniteMeasureOnCompacts.map _ e
  let : IsOpenPosMeasure σ := e.continuous.isOpenPosMeasure_map e.surjective
  refine { map_mul_left_eq_self := fun p => ?_ }
  let q := e.symm p
  have he : (p * ·) ∘ e = e ∘ shift K B q := by
    funext x
    change p * e x = e (shift K B q x)
    rw [shift_mul K B q x, e.apply_symm_apply]
  have hf : Continuous (fun x : M × U => (shift K B q x).2) :=
    ((B.continuous_leviAction R).comp (continuous_fst.inv.prodMk continuous_const)).mul continuous_snd
  have hp : MeasurePreserving (shift K B q) (μ.prod ν) (μ.prod ν) :=
    (measurePreserving_mul_left μ q.1).skew_product hf.measurable
      (Filter.Eventually.of_forall fun t => map_mul_left_eq_self ν (B.leviAction R t⁻¹ q.2))
  change Measure.map (p * ·) σ = σ
  rw [show σ = (μ.prod ν).map e from rfl, Measure.map_map (measurable_const_mul _) e.measurable,
    he, ← Measure.map_map e.measurable hp.measurable, hp.map_eq]

/-- Every block general linear group is unimodular, hence so is their product. -/
theorem kpInfiniteLevi_modularCharacter (m : M) : modularCharacter m = 1 := by
  rw [Langlands.ProductMeasure.modularCharacter_pi]
  exact Finset.prod_eq_one fun i _ => kpInfiniteGL_modularCharacter K (m i)

private theorem prodHaar_map_right (μ : Measure M) [μ.IsHaarMeasure] (q : M × U) :
    ((μ.prod (kpInfiniteRadicalHaar K B)).map (kpInfiniteLeviRadical K B)).map
      (fun x => x * kpInfiniteLeviRadical K B q) =
        (infiniteLeviCharacter K B q.1 : ℝ≥0) •
          (μ.prod (kpInfiniteRadicalHaar K B)).map (kpInfiniteLeviRadical K B) := by
  let ν := kpInfiniteRadicalHaar K B
  let : ν.IsHaarMeasure := kpInfiniteRadicalHaar_isHaarMeasure K B
  let : ν.IsMulRightInvariant := kpInfiniteRadicalHaar_isMulRightInvariant K B
  let e := kpInfiniteLeviRadical K B
  let f : U → U := fun u => B.leviAction R q.1⁻¹ u * q.2
  have ha : Measurable (B.leviAction R q.1⁻¹) :=
    ((B.continuous_leviAction R).comp (continuous_const.prodMk continuous_id)).measurable
  have hf : Measurable f := ha.mul_const q.2
  have hm : μ.map (fun x => x * q.1) = μ := by
    rw [map_right_mul_eq_modularCharacterFun_smul,
      show modularCharacterFun q.1 = 1 from kpInfiniteLevi_modularCharacter K B q.1, one_smul]
  have hu : ν.map f = (infiniteLeviCharacter K B q.1 : ℝ≥0) • ν := by
    change ν.map ((fun u => u * q.2) ∘ (B.leviAction R q.1⁻¹)) = _
    rw [← Measure.map_map (measurable_mul_const _) ha, kpInfiniteRadicalHaar_map,
      map_inv, Units.val_inv_eq_inv_val, inv_inv,
      Measure.map_smul _ (measurable_mul_const _).aemeasurable, map_mul_right_eq_self ν]
  have he : (fun x => x * e q) ∘ e = e ∘ Prod.map (fun x => x * q.1) f := by
    funext x
    exact (shift_mul K B x q).symm
  change ((μ.prod ν).map e).map _ = _
  rw [Measure.map_map (measurable_mul_const (e q)) e.measurable, he,
    ← Measure.map_map e.measurable ((measurable_mul_const q.1).prodMap hf),
    ← Measure.map_prod_map μ ν (measurable_mul_const q.1) hf, hm, hu,
    Measure.prod_smul_right, Measure.map_smul _ e.measurable.aemeasurable]

/-- Intrinsic modular character of the infinite adelic parabolic, with the
right-translation pushforward convention. -/
theorem kpInfiniteParabolic_modularCharacter (p : Q) :
    modularCharacter p = (kpInfiniteBlockModulus K B p : ℝ≥0) := by
  obtain ⟨q,rfl⟩ := (kpInfiniteLeviRadical K B).surjective p
  have hq : kpInfiniteBlockModulus K B (kpInfiniteLeviRadical K B q) =
      infiniteLeviCharacter K B q.1 := by
    change infiniteLeviCharacter K B (B.leviProjection R _) = _
    have hu : B.leviProjection R q.2.val = 1 := q.2.property
    rw [kpInfiniteLeviRadical_apply, map_mul, hu, mul_one]
    simp
  let μ : Measure M := haar
  let ν := kpInfiniteRadicalHaar K B
  let : ν.IsHaarMeasure := kpInfiniteRadicalHaar_isHaarMeasure K B
  let σ := (μ.prod ν).map (kpInfiniteLeviRadical K B)
  let : σ.IsHaarMeasure := prodHaar K B μ ν
  have hscale : σ.map (fun x => x * kpInfiniteLeviRadical K B q) =
      (infiniteLeviCharacter K B q.1 : ℝ≥0) • σ := prodHaar_map_right K B μ q
  change modularCharacterFun _ = _
  rw [hq, modularCharacterFun_eq_haarScalarFactor σ]
  rw! [hscale]
  simp [haarScalarFactor_smul]

end Langlands.KazhdanPatterson
