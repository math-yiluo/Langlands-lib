import Langlands.Analysis.Local.ProductRightInvariantFactors
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.WeightedOrbitalSubgroupDescent
import Langlands.Shimura.PEL.HarrisKottwitzSplitHaar
import Langlands.Shimura.PEL.HarrisKottwitzTraceHaarTransport

/-! # Compatible quotient measures in the three geometric factors -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

private theorem productRightInvariantFactors_of_map
    {G H L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
    (e : G × H ≃ₜ* L) (μ : Measure G) (ν : Measure H)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] [(Measure.map e (μ.prod ν)).IsMulRightInvariant] :
    μ.IsMulRightInvariant ∧ ν.IsMulRightInvariant := by
  let : SigmaFinite μ := sigmaFinite_of_locallyFinite
  let : SigmaFinite ν := sigmaFinite_of_locallyFinite
  have hr := isMulRightInvariant_map e.symm (Measure.map e (μ.prod ν))
  have hm : (Measure.map e (μ.prod ν)).map e.symm = μ.prod ν :=
    e.toHomeomorph.toMeasurableEquiv.symm.map_map_symm
  exact productRightInvariantFactors μ ν inferInstance (hm ▸ hr)

private theorem compatibleOrbitMeasure
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (x : G) (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (μ : Measure (twistedCentralizer (MonoidHom.id G) x)) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] :
    CompatibleMeasureExists (twistedCentralizer (MonoidHom.id G) x) m μ := by
  let C := twistedCentralizer (MonoidHom.id G) x
  have hc := isClosed_twistedCentralizer_id x
  let : LocallyCompactSpace C := hc.locallyCompactSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set G)
  let : m.Regular := regular_of_haar_secondCountable m
  let : μ.Regular := regular_of_haar_secondCountable μ
  exact compatibleMeasureExists C hc m μ

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A} (p : ℕ) [Fact p.Prime] (γ : σ.similitudes)

local notation "G₁" => normOne σ
local notation "Gf" => σ.FiniteAdelicPoints
local notation "Gp" => σ.Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "Gaway" => σ.PrimeToPoints p
local notation "H" => QuotientPoints σ
local notation "γ₁" => normalized σ (σ.diagonalPoints ℝ γ)
local notation "γf" => σ.finiteAdelicDiagonal γ
local notation "γp" => (localSplit p σ γf).1
local notation "γaway" => (localSplit p σ γf).2
local notation "C₁" => twistedCentralizer (MonoidHom.id G₁) γ₁
local notation "Cf" => twistedCentralizer (MonoidHom.id Gf) γf
local notation "Cp" => twistedCentralizer (MonoidHom.id Gp) γp
local notation "Caway" => twistedCentralizer (MonoidHom.id Gaway) γaway

/-- Two-sided transported products of ambient and centralizer Haar measures
admit compatible orbital quotient measures in all three factors. -/
abbrev RegularGeometricQuotientExistenceStatement : Prop :=
  ∀ [SecondCountableTopology Gf]
    (m₁ : Measure G₁) (mp : Measure Gp) (maway : Measure Gaway)
    [m₁.IsHaarMeasure] [mp.IsHaarMeasure] [maway.IsHaarMeasure]
    (μ₁ : Measure C₁) (μp : Measure Cp) (μaway : Measure Caway)
    [μ₁.IsHaarMeasure] [μp.IsHaarMeasure] [μaway.IsHaarMeasure],
    (realFiniteAmbientMeasure m₁ (splitFiniteAmbientMeasure p mp maway)).IsMulRightInvariant →
    (realFiniteCentralizerMeasure γ μ₁
      (splitFiniteCentralizerMeasure p γf μp μaway)).IsMulRightInvariant →
    ∃ (h₁ : μ₁.IsMulRightInvariant) (hp : μp.IsMulRightInvariant)
      (haway : μaway.IsMulRightInvariant),
      letI := h₁
      letI := hp
      letI := haway
      CompatibleMeasureExists C₁ m₁ μ₁ ∧
        CompatibleMeasureExists Cp mp μp ∧ CompatibleMeasureExists Caway maway μaway

set_option maxHeartbeats 1600000 in
theorem regularGeometricQuotientExistence : RegularGeometricQuotientExistenceStatement p γ := by
  intro _ m₁ mp maway _ _ _ μ₁ μp μaway _ _ _ hamb hcent
  let e := localSplit p σ
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : SecondCountableTopology Gp :=
    (e.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft (1 : Gaway))).secondCountableTopology
  let : SecondCountableTopology Gaway :=
    (e.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight (1 : Gp))).secondCountableTopology
  let : T2Space Gp := σ.points_t2Space _
  let : T2Space (PrimeToFiniteAdeles p) := t2Space_primeToFiniteAdeles p
  let : T2Space Gaway := σ.points_t2Space _
  let : LocallyCompactSpace (Gp × Gaway) :=
    e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : LocallyCompactSpace Gp := (isOpenQuotientMap_fst (Y := Gaway)).locallyCompactSpace
  let : LocallyCompactSpace Gaway := (isOpenQuotientMap_snd (X := Gp)).locallyCompactSpace
  let : LocallyCompactSpace C₁ := (isClosed_twistedCentralizer_id γ₁).locallyCompactSpace
  let : LocallyCompactSpace Cp := (isClosed_twistedCentralizer_id γp).locallyCompactSpace
  let : LocallyCompactSpace Caway := (isClosed_twistedCentralizer_id γaway).locallyCompactSpace
  let : LocallyCompactSpace Cf := (isClosed_twistedCentralizer_id γf).locallyCompactSpace
  let : SecondCountableTopology C₁ := TopologicalSpace.Subtype.secondCountableTopology (C₁ : Set G₁)
  let : SecondCountableTopology Cp := TopologicalSpace.Subtype.secondCountableTopology (Cp : Set Gp)
  let : SecondCountableTopology Caway :=
    TopologicalSpace.Subtype.secondCountableTopology (Caway : Set Gaway)
  let : SecondCountableTopology Cf := TopologicalSpace.Subtype.secondCountableTopology (Cf : Set Gf)
  let : SigmaFinite maway := sigmaFinite_of_locallyFinite
  let : SigmaFinite μaway := sigmaFinite_of_locallyFinite
  let r : G₁ × Gf ≃ₜ* H := ⟨MulEquiv.refl _, continuous_id, continuous_id⟩
  let mf := splitFiniteAmbientMeasure p mp maway
  let : mf.IsHaarMeasure := e.symm.isHaarMeasure_map (mp.prod maway)
  let : (Measure.map r (m₁.prod mf)).IsMulRightInvariant := hamb
  obtain ⟨hMr, hMf⟩ := productRightInvariantFactors_of_map r m₁ mf
  let : (Measure.map e.symm (mp.prod maway)).IsMulRightInvariant := hMf
  obtain ⟨hMp, hMa⟩ := productRightInvariantFactors_of_map e.symm mp maway
  let f : Cp × Caway ≃ₜ* Cf := (prodSubgroupHomeomorph Cp Caway).symm.trans
    (twistedCentralizerProductEquiv e.symm (MonoidHom.id _) (MonoidHom.id _)
      (MonoidHom.id _) (fun _ => rfl) γf)
  let c : C₁ × Cf ≃ₜ* centralizer σ γ := (prodSubgroupHomeomorph C₁ Cf).symm.trans
    (twistedCentralizerProductEquiv r (MonoidHom.id _) (MonoidHom.id _)
      (MonoidHom.id _) (fun _ => rfl) (rationalPoint σ γ))
  have hmap (U V W : Type) [Group U] [Group V] [Group W]
      [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
      [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
      [BorelSpace U] [BorelSpace V] [BorelSpace W]
      (a : U ≃ₜ* V) (b : V ≃ₜ* W) (μ : Measure U) :
      (μ.map a).map b = μ.map (a.trans b) := by
    exact Measure.map_map
      (show Measurable (b : V → W) from b.continuous.measurable)
      (show Measurable (a : U → V) from a.continuous.measurable)
  have hf : splitFiniteCentralizerMeasure p γf μp μaway = (μp.prod μaway).map f := by
    exact hmap (Cp × Caway) (Subgroup.prod Cp Caway) Cf _ _ _
  rw [hf] at hcent
  have hc : realFiniteCentralizerMeasure γ μ₁ ((μp.prod μaway).map f) =
      (μ₁.prod ((μp.prod μaway).map f)).map c := by
    exact hmap (C₁ × Cf) (Subgroup.prod C₁ Cf) (centralizer σ γ) _ _ _
  rw [hc] at hcent
  let : ((μp.prod μaway).map f).IsHaarMeasure := f.isHaarMeasure_map (μp.prod μaway)
  let := hcent
  obtain ⟨h₁, hf'⟩ := productRightInvariantFactors_of_map c μ₁ ((μp.prod μaway).map f)
  let := hf'
  obtain ⟨hp, ha⟩ := productRightInvariantFactors_of_map f μp μaway
  let := hMr
  let := hMp
  let := hMa
  let := h₁
  let := hp
  let := ha
  exact ⟨h₁, hp, ha, compatibleOrbitMeasure γ₁ m₁ μ₁,
    compatibleOrbitMeasure γp mp μp, compatibleOrbitMeasure γaway maway μaway⟩

end Langlands.Shimura.KottwitzGlobal
