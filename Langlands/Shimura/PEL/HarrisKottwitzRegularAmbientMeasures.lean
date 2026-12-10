import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.Shimura.PEL.HarrisKottwitzSplitHaar
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFiniteTest
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzGeometricMeasures
import Langlands.Shimura.Unitary.KottwitzSplitChartSemisimpleIntegrability
import Langlands.TraceFormula.SplitOrbitalMatching

/-! # Ambient measures and geometric data for a split Harris test -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Topology TopologicalSpace
open Langlands.GroupScheme
open Langlands.Global Langlands.Shimura.CompactOpenLevel Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzReal
open Langlands.Shimura.KottwitzUnramified
open scoped Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance] finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {p : ℕ} [Fact p.Prime]

local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gp" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)
local notation "Gaway" => (σ).PrimeToPoints p

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

private def levelCompacts {G : Type} [Group G] [TopologicalSpace G]
    (J : CompactOpenLevel G) : PositiveCompacts G :=
  ⟨⟨J.subgroup, J.isCompact⟩, J.openSubgroup.isOpen.interior_eq.symm ▸ ⟨1, J.subgroup.one_mem⟩⟩

variable (J : CompactOpenLevel Gf) (V : CompactOpenLevel Gaway)
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  (hsplit : J.subgroup.map ((σ).finiteAdelicPointsSplit p
      (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
    (c.level.comap ((σ).dividingLocalMap p
      ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod V.subgroup)

include C hsplit in
/-- The factor measures of a split level can be normalized together with the
measure on the unramified extension group. The resulting product is a
Harris ambient Haar measure for the full compact open level. -/
theorem exists_normalizedSplitHaar
    (hdiv : D.IsDivision)
    {θ : ℂ →+* PadicAlgCl p} {nfun : (F →+* ℂ) → ℕ} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ nfun j) (μreal : Measure (normOne σ)) [μreal.IsHaarMeasure] :
    letI := T.extension.localData.topology
    ∃ (μbase : Measure Gp) (μaway : Measure Gaway) (μext : Measure T.ExtensionPoints),
      μbase.IsHaarMeasure ∧ μaway.IsHaarMeasure ∧ μext.IsHaarMeasure ∧
      μbase (c.level : Set _) = 1 ∧ μaway (V.subgroup : Set _) = 1 ∧
      μext (T.extensionSubgroup : Set _) = 1 ∧
      IsProductHaar σ μreal J.subgroup
        (realFiniteAmbientMeasure μreal (splitFiniteAmbientMeasure p μbase μaway)) := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := extension_isTopologicalRing T
  have := T.extension.localData.fieldT2
  have : LocallyCompactSpace T.extension.field.Carrier :=
    T.extension.localData.localField.toLocallyCompactSpace
  have := AlgebraInvolution.points_t2Space σ T.extension.field.Carrier
  have := AlgebraInvolution.points_locallyCompactSpace σ T.extension.field.Carrier
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_t2Space σ (BaseField p)
  have := AlgebraInvolution.points_locallyCompactSpace σ (BaseField p)
  have := t2Space_primeToFiniteAdeles p
  have := locallyCompactSpace_primeToFiniteAdeles p
  have := AlgebraInvolution.points_t2Space σ (PrimeToFiniteAdeles p)
  have := AlgebraInvolution.points_locallyCompactSpace σ (PrimeToFiniteAdeles p)
  let : SecondCountableTopology (QuotientPoints σ) :=
    (quotientPoints_polishSpace D C).toSecondCountableTopology
  let : SecondCountableTopology (normOne σ × Gf) :=
    inferInstanceAs (SecondCountableTopology (QuotientPoints σ))
  let : SecondCountableTopology Gf :=
    (isEmbedding_prodMkRight (1 : normOne σ)).secondCountableTopology
  let : SecondCountableTopology Gaway := ((localSplit p σ).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkRight (1 : Gp))).secondCountableTopology
  let μbase := Measure.haarMeasure (levelCompacts T.baseLevel)
  let μaway := Measure.haarMeasure (levelCompacts V)
  let μext := Measure.haarMeasure (levelCompacts T.extensionLevel)
  have hbase : μbase (c.level : Set Gp) = 1 := Measure.haarMeasure_self
  have haway : μaway (V.subgroup : Set Gaway) = 1 := Measure.haarMeasure_self
  have hext : μext (T.extensionSubgroup : Set T.ExtensionPoints) = 1 := Measure.haarMeasure_self
  refine ⟨μbase, μaway, μext, inferInstance, inferInstance, inferInstance, hbase, haway, hext, ?_⟩
  rw [← productHaarMeasure_eq_split D C hdiv p μreal J hsplit μbase μaway hbase haway]
  exact (productHaarMeasure D C hdiv μreal J.subgroup J.openSubgroup.isOpen J.isCompact).property

omit [IsScalarTower ℚ F A] in
include C in
/-- The prime-to-`p` factor of a Harris ambient product Haar measure is right invariant. -/
theorem isMulRightInvariant_away_of_splitProductHaar
    (μreal : Measure (normOne σ)) [μreal.IsHaarMeasure]
    (μbase : Measure Gp) [μbase.IsHaarMeasure] (μaway : Measure Gaway) [μaway.IsHaarMeasure]
    (hμ : IsProductHaar σ μreal J.subgroup
      (realFiniteAmbientMeasure μreal (splitFiniteAmbientMeasure p μbase μaway))) :
    μaway.IsMulRightInvariant := by
  let : T2Space (normOne σ) := t2Space_normOne σ
  let : LocallyCompactSpace (normOne σ) := locallyCompactSpace_normOne σ
  let : SecondCountableTopology (normOne σ) := secondCountableTopology_normOne σ
  let : SecondCountableTopology (QuotientPoints σ) :=
    (quotientPoints_polishSpace D C).toSecondCountableTopology
  let : SecondCountableTopology (normOne σ × Gf) :=
    inferInstanceAs (SecondCountableTopology (QuotientPoints σ))
  let : SecondCountableTopology Gf :=
    (isEmbedding_prodMkRight (1 : normOne σ)).secondCountableTopology
  let e := localSplit p σ
  let : SecondCountableTopology Gp := (e.symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkLeft (1 : Gaway))).secondCountableTopology
  let : SecondCountableTopology Gaway := (e.symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkRight (1 : Gp))).secondCountableTopology
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_t2Space σ (BaseField p)
  have := AlgebraInvolution.points_locallyCompactSpace σ (BaseField p)
  have := locallyCompactSpace_primeToFiniteAdeles p
  have := AlgebraInvolution.points_locallyCompactSpace σ (PrimeToFiniteAdeles p)
  let μf := splitFiniteAmbientMeasure p μbase μaway
  let : μf.IsHaarMeasure := e.symm.isHaarMeasure_map (μbase.prod μaway)
  let eReal : (normOne σ × Gf) ≃ₜ* QuotientPoints σ := ContinuousMulEquiv.refl _
  let μH := realFiniteAmbientMeasure μreal μf
  let : μH.IsMulRightInvariant := hμ.isMulRightInvariant
  have hm : μH.map eReal.symm = μreal.prod μf := by
    change ((μreal.prod μf).map eReal).map eReal.symm = _
    have hf : Measurable (eReal : normOne σ × Gf → QuotientPoints σ) :=
      eReal.continuous.measurable
    have hg : Measurable (eReal.symm : QuotientPoints σ → normOne σ × Gf) :=
      eReal.symm.continuous.measurable
    rw [Measure.map_map hg hf,
      show (eReal.symm : QuotientPoints σ → normOne σ × Gf) ∘ eReal = id from
        funext eReal.symm_apply_apply, Measure.map_id]
  let : (μreal.prod μf).IsMulRightInvariant :=
    hm ▸ Langlands.QuotientIntegration.isMulRightInvariant_map eReal.symm μH
  obtain ⟨B, hBc, hBn⟩ := exists_compact_mem_nhds (1 : normOne σ)
  let : μf.IsMulRightInvariant :=
    Langlands.TraceFormula.isMulRightInvariant_snd_of_prod μreal μf B
      hBc.isClosed.measurableSet (μreal.measure_pos_of_mem_nhds hBn).ne' hBc.measure_lt_top.ne
  have hmap : μf.map e = μbase.prod μaway := by
    change ((μbase.prod μaway).map e.symm).map e = _
    have hf : Measurable (e : Gf → Gp × Gaway) := e.continuous.measurable
    have hg : Measurable (e.symm : Gp × Gaway → Gf) := e.symm.continuous.measurable
    rw [Measure.map_map hf hg,
      show (e : Gf → Gp × Gaway) ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  let : (μbase.prod μaway).IsMulRightInvariant :=
    hmap ▸ Langlands.QuotientIntegration.isMulRightInvariant_map e μf
  obtain ⟨U, hUc, hUn⟩ := exists_compact_mem_nhds (1 : Gp)
  exact Langlands.TraceFormula.isMulRightInvariant_snd_of_prod μbase μaway U
    hUc.isClosed.measurableSet (μbase.measure_pos_of_mem_nhds hUn).ne' hUc.measure_lt_top.ne

open scoped CategoryTheory.MonObj in
omit [IsCMField F] in
include C in
/-- Haar measures on the Harris group over the test's unramified extension are right invariant. -/
theorem isMulRightInvariant_extensionHaar
    {θ : ℂ →+* PadicAlgCl p} {nfun : (F →+* ℂ) → ℕ} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ nfun j) :
    letI := T.extension.localData.topology
    ∀ (m : Measure T.ExtensionPoints) [m.IsHaarMeasure], m.IsMulRightInvariant := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := extension_isTopologicalRing T
  let := T.extension.localData.fieldT2
  let := T.extension.localData.moduleTopology
  intro m _
  let k := T.extension.field.Carrier
  let : LocallyCompactSpace k := T.extension.localData.localField.toLocallyCompactSpace
  let : SecondCountableTopology k := secondCountable_of_isModuleTopology (Padic p) k
  let : LocallyCompactSpace T.ExtensionPoints := AlgebraInvolution.points_locallyCompactSpace σ k
  let : T2Space T.ExtensionPoints := AlgebraInvolution.points_t2Space σ k
  let : SecondCountableTopology T.ExtensionPoints := points_secondCountableTopology σ k
  let G := D.rationalGroupScheme
  let Gk := (GroupScheme.baseChange (Spec.algebraMap ℚ k)).obj G
  have hGk : IsConnectedReductive Gk :=
    connectedReductiveFieldExtensionStatement ℚ k G (D.rationalGroupScheme_isConnectedReductive C)
  let := hGk.isAffineHom
  let : IsAffine Gk.X.left := isAffine_of_isAffineHom Gk.X.hom
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of ℚ k)) :=
    G.affinePointsTopologicalSpace (CommAlgCat.of ℚ k)
  let : TopologicalSpace (Gk.affinePoints (CommAlgCat.of k k)) :=
    Gk.affinePointsTopologicalSpace (CommAlgCat.of k k)
  let e := (AlgebraInvolution.SchemeModel.affinePointsContinuousEquiv
    D.rationalBasis σ k).symm.trans (affinePointsBaseChangeContinuousMulEquiv ℚ k k G)
  let : IsTopologicalGroup (Gk.affinePoints (CommAlgCat.of k k)) :=
    Gk.affinePointsIsTopologicalGroup (CommAlgCat.of k k)
  let : LocallyCompactSpace (Gk.affinePoints (CommAlgCat.of k k)) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : T2Space (Gk.affinePoints (CommAlgCat.of k k)) :=
    e.symm.toHomeomorph.isEmbedding.t2Space
  have hdet : Lie.adjointDeterminantCharacter Gk = 0 :=
    Lie.connectedReductiveAdjointDeterminant_of_centralDerivedProduct
      reductiveCentralDerivedProduct k Gk hGk
  let : m.Regular := Langlands.TraceFormula.regular_of_isHaarMeasure m
  apply Langlands.Haar.isMulRightInvariant_of_modularCharacter_eq_one _ m
  intro g
  rw [← Langlands.Aubert.General.modularCharacter_continuousMulEquiv e g]
  exact Langlands.Aubert.General.RationalPointFamily.affinePoints_modularCharacter_eq_one
    k Gk hGk.smooth hdet (e g)

include C hsplit in
/-- The product of the Hecke element with the extended spherical test gives
geometric data for their convolution and the real packet average. -/
def geometricSide_splitLocalTest (hdiv : D.IsDivision) {R : Type} [Field R] [CharZero R]
    (ι : R →+* ℂ) (b : LevelHeckeAlgebra R J.subgroup) (f : LevelHeckeAlgebra ℚ c.level)
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} {m : ℕ} (fInf : Fin m → TestFunction σ χ)
    {μreal : Measure (normOne σ)} {μH : Measure (QuotientPoints σ)}
    (hμ : IsProductHaar σ μreal J.subgroup μH) :
    GeometricSide σ μH (packetAverage D fInf)
      (heckeConvolution ι b (splitLocalTest σ p V.subgroup f)) := by
  let a : LevelHeckeAlgebra R J.subgroup := splitLocalHeckeElement (R := R) hsplit f
  have htest : heckeConvolution ι b (splitLocalTest σ p V.subgroup f) =
      fun g : Gf => ι ((b * a).1 (g : Gf ⧸ J.subgroup)) := by
    rw [show splitLocalTest σ p V.subgroup f =
      (fun g : Gf => ι (a.1 (g : Gf ⧸ J.subgroup))) from
        funext (splitLocalTest_eq_splitLocalHeckeElement hsplit ι f)]
    exact funext (heckeConvolution_levelHecke ι b a)
  rw [htest]
  exact D.kottwitzGeometricSide hdiv (D.rationalGroupScheme_isConnectedReductive C)
    (averageTestFunction σ fInf) ι J (b * a).1 hμ

end Langlands.Shimura.KottwitzGlobal
