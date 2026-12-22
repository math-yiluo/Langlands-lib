import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBorelHaar
import Langlands.Global.RankinSelberg.AdelicDiagonalUnipotentModulus
import Langlands.Global.AdeleQuotientCompactProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped NNReal Classical
open Langlands.Global Langlands.Global.NormOneIdeleClass Langlands.TraceFormula
open Langlands.Global.RankinSelbergGlobal.AdelicDiagonalUnipotentModulus

private theorem map_slide_prod {A U Z G : Type*} [MeasurableSpace A] [MeasurableSpace U]
    [MeasurableSpace Z] [MeasurableSpace G] (μ : Measure A) (ν : Measure U) [SFinite ν]
    (e : A × U → Z) (he : Measurable e) (ρ : Measure Z) (d : ℝ≥0)
    (hρ : ρ = d • (μ.prod ν).map e) (s : A → A) (hs : Measurable s) (c : ℝ≥0)
    (hc : c • μ.map s = μ) (l r : Z → G) (hl : Measurable l) (hr : Measurable r)
    (h : ∀ p : A × U, l (e (s p.1,p.2)) = r (e p)) :
    ρ.map l = c • ρ.map r := by
  have hprod : c • (μ.prod ν).map (Prod.map s id) = μ.prod ν := by
    rw [← Measure.map_prod_map _ _ hs measurable_id,Measure.map_id,← Measure.prod_smul_left,hc]
  have hmap : ((μ.prod ν).map e).map l = c • ((μ.prod ν).map e).map r := by
    rw [Measure.map_map hl he,Measure.map_map hr he]
    conv_lhs => rhs; rw [← hprod]
    rw [Measure.map_smul c (hl.comp he).aemeasurable,
      Measure.map_map (hl.comp he) (hs.prodMap measurable_id)]
    exact congrArg (fun f => c • (μ.prod ν).map f) (funext h)
  rw [hρ,Measure.map_smul d hl.aemeasurable,Measure.map_smul d hr.aemeasurable,hmap,smul_comm]

private theorem exists_smul_map_of_bijective {H G : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (μ : Measure H) [IsHaarMeasure μ] (ρ : Measure G)
    [IsHaarMeasure ρ] (f : H →* G) (hf : Continuous f) (hb : Function.Bijective f) :
    ∃ d : ℝ≥0, ρ = d • μ.map f := by
  let e : H ≃ₜ* G :=
    { MulEquiv.ofBijective f hb with
      continuous_toFun := hf
      continuous_invFun := (Equiv.ofBijective f hb).continuous_symm_iff.mpr
        (f.isOpenMap_of_sigmaCompact hb.surjective hf) }
  let : IsHaarMeasure (μ.map f) := e.isHaarMeasure_map μ
  exact ⟨_,Measure.isMulLeftInvariant_eq_smul ρ (μ.map f)⟩

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => jordanCentralizer F
local notation "I" => normOneIdeles F
local notation "A" => Adeles F
local notation "a" => jordanSection F
local notation "v" => IdeleAbsoluteValue.full F

theorem isClosed_jordanCentralizer [T2Space (AdelicGL.determinantNormOne F 2)] :
    IsClosed (Z : Set N) := by
  rw [← twistedCentralizer_jordanElement F 1]
  exact isClosed_twistedCentralizer _ continuous_id _

/-- The shear and scalar homomorphism to the Jordan centralizer. -/
def jordanShearScalar : (Multiplicative A × (↥I)) →* (↥Z) :=
  MonoidHom.mk' (fun p => jordanNormOne F (p.2,p.1.toAdd)) fun p q =>
    Subtype.ext (Subtype.ext (map_mul jordanCoordinates (p.2.val,p.1) (q.2.val,q.1)))

theorem jordanShearScalar_slide (t : Ideles F) (x : A) (u : I) :
    (a t).val * (jordanNormOne F (u,t.val * x)).val =
      (jordanNormOne F (u,x)).val * (a t).val := by
  have hs := jordanSection_shear F t x
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at hs
  apply Subtype.ext
  change (a t).val.val * (GeneralLinear.scalar u.val * splitShear (t.val * x)) =
    GeneralLinear.scalar u.val * splitShear x * (a t).val.val
  rw [← mul_assoc,← (show GeneralLinear.scalar u.val * (a t).val.val = (a t).val.val * GeneralLinear.scalar u.val from Matrix.GeneralLinearGroup.scalar_commute _ _),mul_assoc,← hs,mul_assoc]

private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
private local instance : MeasurableSpace (Multiplicative (Adeles F)) := borel _
private local instance : BorelSpace (Multiplicative (Adeles F)) := ⟨rfl⟩
private local instance : SecondCountableTopology (Multiplicative (Adeles F)) :=
  adeles_secondCountableTopology F
private local instance : MeasurableSpace (↥(normOneIdeles F)) := borel _
private local instance : BorelSpace (↥(normOneIdeles F)) := ⟨rfl⟩

variable [LocallyCompactSpace (Ideles F)] [SecondCountableTopology (Ideles F)]
  [T2Space (AdelicGL.determinantNormOne F 2)] [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
  [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]

/-- Moving the centralizer to the left of the section supplies the full idèle norm. -/
theorem jordanCentralizer_map_section (μZ : Measure (↥Z)) [IsHaarMeasure μZ] (t : Ideles F) :
    μZ.map (fun z => (a t).val * z.val) =
      (v t : ℝ≥0) • μZ.map (fun z => z.val * (a t).val) := by
  have hI : IsClosed (I : Set (Ideles F)) := isClosed_singleton.preimage (v).continuous
  have : LocallyCompactSpace (I) := hI.locallyCompactSpace
  have : SecondCountableTopology (I) := TopologicalSpace.Subtype.secondCountableTopology (I : Set (Ideles F))
  have : LocallyCompactSpace (Z) := (isClosed_jordanCentralizer F).locallyCompactSpace
  have : SecondCountableTopology (Z) := TopologicalSpace.Subtype.secondCountableTopology (Z : Set N)
  have : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
  have : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let μ : Measure A := Measure.addHaar
  let ν : Measure (↥I) := Measure.haar
  let μ' : Measure (Multiplicative A) := μ
  have : IsHaarMeasure μ' :=
    { toIsFiniteMeasureOnCompacts := (inferInstance : IsFiniteMeasureOnCompacts μ)
      toIsOpenPosMeasure := (inferInstance : IsOpenPosMeasure μ)
      map_mul_left_eq_self x := map_add_left_eq_self μ x.toAdd }
  have hc : Continuous (jordanShearScalar F) := (continuous_jordanNormOne F).comp
    (continuous_snd.prodMk (show Continuous (fun p : Multiplicative A × (↥I) => p.1.toAdd) from continuous_fst))
  have hb : Function.Bijective (jordanShearScalar F) :=
    (jordanNormOne_bijective F).comp (Equiv.prodComm (Adeles F) (↥I)).bijective
  obtain ⟨d,hd⟩ := exists_smul_map_of_bijective (μ'.prod ν) μZ (jordanShearScalar F) hc hb
  have hs := addEquivAddHaarChar_smul_map μ (ContinuousAddEquiv.mulLeft t)
  rw [addEquivAddHaarChar_mulLeft_eq_full F] at hs
  exact map_slide_prod μ' ν (jordanShearScalar F) hc.measurable μZ d hd
    (fun x => Multiplicative.ofAdd (t.val * x.toAdd))
    (show Measurable (fun x : A => t.val * x) from (continuous_const_mul _).measurable)
    (v t : ℝ≥0) hs _ _ (continuous_const.mul continuous_subtype_val).measurable
    (continuous_subtype_val.mul continuous_const).measurable (fun p => jordanShearScalar_slide F t p.1.toAdd p.2)

end Langlands.KazhdanPatterson.RankTwoMoments
