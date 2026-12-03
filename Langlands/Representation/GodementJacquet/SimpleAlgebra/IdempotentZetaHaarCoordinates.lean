import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicHaarFactorization
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicZetaModulus
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaProductIntegration

/-! # The multiplicative Haar charts for the two idempotent zeta integrals -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.CentralSimple
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open Langlands.Automorphic.DivisionHeckeClass
open scoped ENNReal NNReal

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable [TopologicalSpace B] [IsModuleTopology F B] {e : B} (he : IsIdempotentElem e)

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "BlockUnits[" h "]" => (IsIdempotentElem.Corner h)ˣ × (IsIdempotentElem.Corner (IsIdempotentElem.one_sub h))ˣ
local notation "Chart[" K "," h "]" => (K × K) × (BlockUnits[h] × Upper)
private abbrev zetaDiagonalIncl : Leviˣ →* Bˣ := Units.map (Levi).val.toMonoidHom

section Charts

variable [IsTopologicalRing B]
variable (K : OpenSubgroup Bˣ)

/-- The forward Iwasawa coordinates for the compact kernel and its unit argument. -/
def zetaIwasawaPoint (x : Chart[K, he]) : K × Bˣ :=
  (x.1.1, x.1.1.val⁻¹ * (zetaParabolicPoint F he (diagonalCornerUnitsEquiv F he x.2.1) x.2.2).val * x.1.2.val)

/-- The dual Iwasawa coordinates, changing the sign of the upper parameter and inverting
the Levi and ambient arguments of the forward coordinates. -/
def zetaIwasawaDualPoint (x : Chart[K, he]) : K × Bˣ :=
  Prod.map id Inv.inv (zetaIwasawaPoint F he K (x.1, (x.2.1⁻¹, -x.2.2)))

variable [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
variable [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]

private def compactIwasawaPoint (x : BlockUnits[he] × (Upper × K)) : Bˣ :=
  (zetaParabolicPoint F he (diagonalCornerUnitsEquiv F he x.1) x.2.1).val * x.2.2.val

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem continuous_compactIwasawaPoint : Continuous (compactIwasawaPoint F he K) := by
  have hM : Continuous (diagonalCornerUnitsEquiv F he : BlockUnits[he] → Leviˣ) :=
    (diagonalCornerUnitsHomeomorph F he).continuous
  have hU : Continuous (upperCornerUnit F he : Upper → Bˣ) :=
    continuous_subtype_val.comp (upperCornerUnitsEquiv F he).continuous
  have hD : Continuous (zetaDiagonalIncl F (e := e) : Leviˣ → Bˣ) :=
    (continuous_subtype_val : Continuous ((Levi).val : Levi → B)).units_map _
  exact ((hD.comp (hM.comp continuous_fst)).mul (hU.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The forward coordinates are continuous in all variables. -/
theorem continuous_zetaIwasawaPoint : Continuous (zetaIwasawaPoint F he K) := by
  let r (x : Chart[K, he]) := (x.2.1, (x.2.2, x.1.2))
  have hr : Continuous r := by dsimp [r]; fun_prop
  have h := (continuous_compactIwasawaPoint F he K).comp hr
  have ha : Continuous (fun x : Chart[K, he] => x.1.1.val⁻¹) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).inv
  refine (continuous_fst.comp continuous_fst).prodMk ((ha.mul h).congr ?_)
  intro x
  exact (mul_assoc _ _ _).symm

/-- The dual coordinates are continuous in all variables. -/
theorem continuous_zetaIwasawaDualPoint : Continuous (zetaIwasawaDualPoint F he K) := by
  let : IsTopologicalRing he.Corner := IsModuleTopology.isTopologicalRing F he.Corner
  let : IsTopologicalRing he.one_sub.Corner := IsModuleTopology.isTopologicalRing F he.one_sub.Corner
  let : IsTopologicalAddGroup B := inferInstance
  have h : Continuous (fun x : Chart[K, he] => (x.1, (x.2.1⁻¹, -x.2.2))) := by
    exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).inv.prodMk
      (continuous_snd.comp continuous_snd).neg)
  exact (continuous_id.prodMap continuous_inv).comp ((continuous_zetaIwasawaPoint F he K).comp h)

end Charts

section Measure

variable [IsTopologicalRing B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
variable [MeasurableSpace (Subalgebra.centralizer F ({e} : Set B))ˣ]
  [BorelSpace (Subalgebra.centralizer F ({e} : Set B))ˣ]
variable (K : OpenSubgroup Bˣ)
variable [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
variable [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]
variable [MeasurableSpace (he.Corner)ˣ] [BorelSpace (he.Corner)ˣ]
variable [MeasurableSpace (he.one_sub.Corner)ˣ] [BorelSpace (he.one_sub.Corner)ˣ]

/-- For a compact open Iwasawa factor, the forward and dual coordinates push the
same product measure to one common positive finite multiple of the product on
compact-kernel and ambient unit arguments. -/
theorem exists_zetaIwasawaChartMeasure (hK : IsCompact (K : Set Bˣ))
    (hPK : ∀ g : Bˣ, ∃ p ∈ parabolicUnits F he, ∃ k ∈ K, g = p * k)
    (μG : Measure Bˣ) [μG.IsHaarMeasure] [SFinite μG] [μG.IsInvInvariant]
    (μ₁ : Measure (he.Corner)ˣ) [μ₁.IsHaarMeasure] [SFinite μ₁] [μ₁.IsInvInvariant]
    (μ₂ : Measure (he.one_sub.Corner)ˣ) [μ₂.IsHaarMeasure] [SFinite μ₂] [μ₂.IsInvInvariant]
    (ν : Measure Upper) [ν.IsAddHaarMeasure] [SFinite ν] [ν.IsNegInvariant] :
    let μK := μG.comap (K.toSubgroup.subtype : K →* Bˣ)
    let ρ := (μK.prod μK).prod ((μ₁.prod μ₂).prod ν)
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      ρ.map (zetaIwasawaPoint F he K) = c • μK.prod μG ∧
      ρ.map (zetaIwasawaDualPoint F he K) = c • μK.prod μG := by
  let : IsTopologicalRing he.Corner := IsModuleTopology.isTopologicalRing F he.Corner
  let : IsTopologicalRing he.one_sub.Corner := IsModuleTopology.isTopologicalRing F he.one_sub.Corner
  let : SecondCountableTopology he.Corner := secondCountableTopology_of_finiteDimensional F he.Corner
  let : SecondCountableTopology he.one_sub.Corner := secondCountableTopology_of_finiteDimensional F he.one_sub.Corner
  let : SecondCountableTopology (he.Corner)ˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := he.Corner)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (he.one_sub.Corner)ˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := he.one_sub.Corner)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Bˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology K := (IsEmbedding.subtypeVal (p := fun g => g ∈ K)).secondCountableTopology
  let : IsModuleTopology F Levi := isModuleTopology_submodule (Levi).toSubmodule
  let : SecondCountableTopology Levi := secondCountableTopology_of_finiteDimensional F Levi
  let : SecondCountableTopology Leviˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Levi)).isEmbedding.secondCountableTopology
  let μK := μG.comap (K.toSubgroup.subtype : K →* Bˣ)
  let : μK.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := K.toSubgroup.subtype) μG K.isOpen.isOpenEmbedding_subtypeVal
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  let μD := μ₁.prod μ₂
  let E := diagonalCornerUnitsHomeomorph F he
  let μM := μD.map E
  let : μM.IsHaarMeasure := E.isHaarMeasure_map μD
  let : SFinite μM := inferInstanceAs (SFinite (μD.map E))
  obtain ⟨c, hc, hct, hfac⟩ := idempotentParabolicHaarFactorization F he K hK hPK μG μM ν
  let R (x : Chart[K, he]) := (x.1.1, (x.2.1, (x.2.2, x.1.2)))
  let ρ := (μK.prod μK).prod (μD.prod ν)
  have hR : MeasurePreserving R ρ (μK.prod (μD.prod (ν.prod μK))) := by
    let h₁ := measurePreserving_prodAssoc μK μK (μD.prod ν)
    let h₂ := (MeasurePreserving.id μK).prod (Measure.measurePreserving_swap (μ := μK) (ν := μD.prod ν))
    let h₃ := (MeasurePreserving.id μK).prod (measurePreserving_prodAssoc μD ν μK)
    exact h₃.comp (h₂.comp h₁)
  let V := compactIwasawaPoint F he K
  have hV : Measurable V := (continuous_compactIwasawaPoint F he K).measurable
  have hVM : (μD.prod (ν.prod μK)).map V = c • μG := by
    let M (p : Leviˣ × (Upper × K)) := zetaDiagonalIncl F p.1 * (upperCornerUnit F he p.2.1 * p.2.2.val)
    have hM : Measurable M := by
      have hDi : Continuous (zetaDiagonalIncl F (e := e) : Leviˣ → Bˣ) :=
        (continuous_subtype_val : Continuous ((Levi).val : Levi → B)).units_map _
      have hU : Continuous (upperCornerUnit F he : Upper → Bˣ) :=
        continuous_subtype_val.comp (upperCornerUnitsEquiv F he).continuous
      exact (hDi.comp continuous_fst).measurable.mul
        ((hU.comp (continuous_fst.comp continuous_snd)).measurable.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).measurable)
    change (μM.prod (ν.prod μK)).map M = c • μG at hfac
    have hE : Measurable E := E.continuous.measurable
    have hVE : V = M ∘ Prod.map E id := by
      funext x
      simp only [V, M, compactIwasawaPoint, Function.comp_apply,
        zetaParabolicPoint_val, mul_assoc]
      rfl
    rw [hVE, ← Measure.map_map hM (hE.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hE measurable_id, Measure.map_id]
    exact hfac
  let S (x : K × Bˣ) := (x.1, x.1.val⁻¹ * x.2)
  have hS : MeasurePreserving S (μK.prod μG) (μK.prod μG) :=
    (MeasurePreserving.id μK).skew_product ((measurable_subtype_coe.comp measurable_fst).inv.mul measurable_snd)
      (Filter.Eventually.of_forall fun k => map_mul_left_eq_self μG k.val⁻¹)
  have hT : MeasurePreserving (Prod.map id V ∘ R) ρ (μK.prod (c • μG)) :=
    ((MeasurePreserving.id μK).prod (show MeasurePreserving V _ _ from ⟨hV, hVM⟩)).comp hR
  have hPoint : zetaIwasawaPoint F he K = S ∘ Prod.map id V ∘ R := by
    funext x
    simp only [zetaIwasawaPoint, S, V, R, compactIwasawaPoint, Function.comp_apply, Prod.map_apply, id_eq, mul_assoc]
  have hP : ρ.map (zetaIwasawaPoint F he K) = c • μK.prod μG := by
    rw [hPoint, ← Measure.map_map hS.measurable hT.measurable, hT.map_eq,
      Measure.prod_smul_right, Measure.map_smul c hS.measurable.aemeasurable, hS.map_eq]
  refine ⟨c, hc, hct, hP, ?_⟩
  let I (x : Chart[K, he]) := (x.1, (x.2.1⁻¹, -x.2.2))
  have hI : MeasurePreserving I ρ ρ :=
    (MeasurePreserving.id (μK.prod μK)).prod
      (((measurePreserving_inv μ₁).prod (measurePreserving_inv μ₂)).prod (measurePreserving_neg ν))
  have hInv := (MeasurePreserving.id μK).prod (measurePreserving_inv μG)
  have hm := (continuous_zetaIwasawaPoint F he K).measurable
  change ρ.map (Prod.map id Inv.inv ∘ zetaIwasawaPoint F he K ∘ I) = _
  rw [← Measure.map_map hInv.measurable (hm.comp hI.measurable),
    ← Measure.map_map hm hI.measurable, hI.map_eq, hP,
    Measure.map_smul c hInv.measurable.aemeasurable, hInv.map_eq]

end Measure

end Langlands.GodementJacquet.SimpleAlgebra
