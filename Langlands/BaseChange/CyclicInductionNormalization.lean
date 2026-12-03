import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.Group.GL.IntegralSubgroup
import Langlands.Group.GL.LocalFieldTopology
import Langlands.LocalField.PadicResidueNormalization
import Langlands.LocalField.PadicTowerModuleTopology
import Langlands.Representation.Unramified.HeckeOperators
import Langlands.BaseChange.CyclicInductionRestriction

/-! # Integral embedding and Haar normalization for cyclic induction -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure Langlands.JacquetLanglands Langlands.Unramified
open Langlands.QuotientIntegration Langlands.TraceFormula _root_.Topology
open scoped NNReal

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] {d m : ℕ} (b : Module.Basis (Fin d) F.Carrier E.Carrier)

local notation "OF" => F.canonicalTopologicalData.Integers
local notation "OE" => E.canonicalTopologicalData.Integers

private theorem leftMulMatrix_integer_entries_iff
    (hbas : ∀ x : E.Carrier, x ∈ OE ↔ ∀ i, b.repr x i ∈ OF) (a : E.Carrier) :
    (∀ i j, (Algebra.leftMulMatrix b a) i j ∈ OF) ↔ a ∈ OE := by
  constructor
  · intro hm
    have hb : ∀ j, b.repr (1 : E.Carrier) j ∈ OF := (hbas 1).mp (OE).one_mem
    have hv := Algebra.leftMulMatrix_mulVec_repr b a (1 : E.Carrier)
    rw [mul_one] at hv
    apply (hbas a).mpr
    intro i
    rw [← hv, Matrix.mulVec, dotProduct]
    exact (OF).sum_mem fun j _ => (OF).mul_mem (hm i j) (hb j)
  · intro ha i j
    have hj : b j ∈ OE := (hbas (b j)).mpr fun k => by
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact (OF).one_mem
      · exact (OF).zero_mem
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact (hbas _).mp ((OE).mul_mem ha hj) i

private theorem restrictionMatrixAlgHom_integer_entries_iff
    (hbas : ∀ x : E.Carrier, x ∈ OE ↔ ∀ i, b.repr x i ∈ OF)
    (A : Matrix (Fin m) (Fin m) E.Carrier) :
    (∀ i j, (restrictionMatrixAlgHom b m A) i j ∈ OF) ↔ (∀ i j, A i j ∈ OE) := by
  let e : Fin m × Fin d ≃ Fin (m * d) := finProdFinEquiv
  have hEntry (i j : Fin m) (k l : Fin d) :
      restrictionMatrixAlgHom b m A (e (i, k)) (e (j, l)) = (Algebra.leftMulMatrix b (A i j)) k l := by
    change (Algebra.leftMulMatrix b (A (e.symm (e (i, k))).1 (e.symm (e (j, l))).1))
      (e.symm (e (i, k))).2 (e.symm (e (j, l))).2 = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  constructor
  · intro hi i j
    apply (leftMulMatrix_integer_entries_iff F E b hbas (A i j)).mp
    intro k l
    rw [← hEntry]
    exact hi _ _
  · intro hi a c
    obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨j, l⟩, rfl⟩ := e.surjective c
    rw [hEntry]
    exact (leftMulMatrix_integer_entries_iff F E b hbas _).mpr (hi i j) k l

/-- An integral basis identifies the integral compact of the smaller group with the
preimage of the integral compact of the ambient group. -/
theorem restrictionEmbedding_mem_integralSubgroup_iff
    (hbas : ∀ x : E.Carrier, LocalField.residueNormalizedAbsoluteValue E.Carrier x ≤ 1 ↔
      ∀ i, LocalField.residueNormalizedAbsoluteValue F.Carrier (b.repr x i) ≤ 1)
    (g : GeneralLinear m E.Carrier) :
    restrictionEmbedding b m g ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin (m * d)) OF ↔
      g ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin m) OE := by
  have hbas' (x : E.Carrier) : x ∈ OE ↔ ∀ i, b.repr x i ∈ OF := by
    simpa only [PadicField.TopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs,
      PadicField.TopologicalData.normalizedAbs_le_one_iff_mem_integers] using hbas x
  rw [Langlands.GeneralLinearGroup.mem_integralSubgroup,
    Langlands.GeneralLinearGroup.mem_integralSubgroup, ← map_inv]
  change ((∀ i j, restrictionMatrixAlgHom b m g.val i j ∈ OF) ∧
      (∀ i j, restrictionMatrixAlgHom b m (g⁻¹).val i j ∈ OF)) ↔
    (∀ i j, g.val i j ∈ OE) ∧ (∀ i j, (g⁻¹).val i j ∈ OE)
  rw [restrictionMatrixAlgHom_integer_entries_iff F E b hbas',
    restrictionMatrixAlgHom_integer_entries_iff F E b hbas']

variable [IsScalarTower (Padic p) F.Carrier E.Carrier]

/-- Restriction of scalars is a closed topological embedding on the general linear groups. -/
theorem isClosedEmbedding_padicRestrictionEmbedding : IsClosedEmbedding (restrictionEmbedding b m) := by
  let : IsModuleTopology F.Carrier E.Carrier := PadicField.padicTowerModuleTopology p F E
  let : T2Space E.Carrier := E.canonicalTopologicalData.fieldT2
  let : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
  exact isClosedEmbedding_restrictionEmbedding b

variable [FiniteDimensional F.Carrier E.Carrier]

/-- The common regular centralizer with its actual local-field topology. -/
def restrictionCentralizerContinuousMulEquiv (γ : GeneralLinear m E.Carrier)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    glCentralizer γ ≃ₜ* glCentralizer (restrictionEmbedding b m γ) := by
  let C := glCentralizer γ
  let D := glCentralizer (restrictionEmbedding b m γ)
  let ρ := restrictionEmbedding b m
  have hCD : C.map ρ = D := glCentralizer_map_restrictionEmbedding b γ hγ
  let f : C →* D := (ρ.comp C.subtype).codRestrict D fun c =>
    hCD ▸ Subgroup.mem_map_of_mem ρ c.property
  have hρ := isClosedEmbedding_padicRestrictionEmbedding F E (m := m) b
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a c h
      exact Subtype.ext (hρ.injective (congrArg Subtype.val h))
    · intro y
      have hy : y.val ∈ C.map ρ := hCD.symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : C ≃* D := MulEquiv.ofBijective f hf
  refine ⟨e, (hρ.continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
  have hEmb : IsInducing (fun c : C => ρ c.val) :=
    hρ.isInducing.comp IsEmbedding.subtypeVal.isInducing
  apply hEmb.continuous_iff.mpr
  have hcomp : (fun c : C => ρ c.val) ∘ e.symm = fun y : D => y.val := by
    funext y
    exact congrArg Subtype.val (e.apply_symm_apply y)
  change Continuous ((fun c : C => ρ c.val) ∘ e.symm)
  rw [hcomp]
  exact continuous_subtype_val

/-- Equality of the two subgroup measures after inclusion in the ambient group
identifies them by the common-centralizer isomorphism. -/
theorem centralizerHaar_eq_map_restriction (γ : GeneralLinear m E.Carrier)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ))
    (μE : Measure (glCentralizer γ)) (μF : Measure (glCentralizer (restrictionEmbedding b m γ)))
    (hμ : Measure.map (fun x : glCentralizer γ => restrictionEmbedding b m x.val) μE =
      Measure.map (fun x : glCentralizer (restrictionEmbedding b m γ) => x.val) μF) :
    Measure.map (restrictionCentralizerContinuousMulEquiv F E b γ hγ) μE = μF := by
  let D := glCentralizer (restrictionEmbedding b m γ)
  have hClosed : IsClosed (D : Set (GeneralLinear (m * d) F.Carrier)) := by
    change IsClosed (glCentralizer (restrictionEmbedding b m γ) : Set (GeneralLinear (m * d) F.Carrier))
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  let e := restrictionCentralizerContinuousMulEquiv F E b γ hγ
  have hIncl : MeasurableEmbedding (Subtype.val : D → GeneralLinear (m * d) F.Carrier) :=
    hClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  apply hIncl.map_injective
  change Measure.map (Subtype.val : D → _) (Measure.map (fun t => e t) μE) = _
  have he : Measurable (fun t : glCentralizer γ => e t) := e.continuous.measurable
  exact (Measure.map_map (μ := μE) hIncl.measurable he).trans hμ

/-- The Haar measure transported by a rank reindexing has mass one on the
integral compact subgroup in the new indices. -/
theorem sphericalHaar_map_reindex_volume_one {r n : ℕ} (h : r + 1 = n) :
    Measure.map (Units.mapEquiv (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr h)).toMulEquiv)
        (sphericalHaar F r)
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) OF : Set (GeneralLinear n F.Carrier)) = 1 := by
  subst n
  have hρ : Units.mapEquiv
      (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr (rfl : r + 1 = r + 1))).toMulEquiv =
      MulEquiv.refl (GeneralLinear (r + 1) F.Carrier) := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [hρ]
  change Measure.map id (sphericalHaar F r) _ = 1
  rw [Measure.map_id]
  have hK : (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) =
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1)) OF).carrier := by
    ext g
    exact Conductor.mem_integralSubgroup OF r g
  change sphericalHaar F r (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1)) OF).carrier = 1
  rw [← hK, sphericalHaar_self]

private theorem kappaOrbitalIntegral_smul_measure
    (κ : F.Carrierˣ →* Circle) {n : ℕ} (g : GeneralLinear n F.Carrier)
    (ν : Measure (LeftQuotient (glCentralizer g))) (c : ℝ≥0)
    (φ : GeneralLinear n F.Carrier → ℂ) :
    kappaOrbitalIntegral κ g (c • ν) φ = (c : ℝ) • kappaOrbitalIntegral κ g ν φ := by
  classical
  by_cases h : ∀ t ∈ glCentralizer g, (κ.comp GeneralLinear.determinant) t = 1
  · simp only [kappaOrbitalIntegral, dite_eq_left h, weightedOrbitalIntegral,
      integral_smul_nnreal_measure, NNReal.smul_def]
  · simp only [kappaOrbitalIntegral, dite_eq_right h, smul_zero]

local instance normalizationGLLocallyCompact (K : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace K.Carrier n

local instance normalizationGLSecondCountable (K : PadicField p) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_secondCountableTopology K.Carrier n

/-- Matching for one pair of compatible measures on the common regular centralizer
implies matching for every compatible pair. -/
theorem kappaMatchAt_of_compatible_pair (κ : F.Carrierˣ →* Circle)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e₀ : E.Carrier) (γ : GeneralLinear m E.Carrier)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ))
    (μG : Measure (GeneralLinear (m * d) F.Carrier)) (μH : Measure (GeneralLinear m E.Carrier))
    (φ : GeneralLinear (m * d) F.Carrier → ℂ) (f : GeneralLinear m E.Carrier → ℂ)
    (μTH : Measure (glCentralizer γ)) [μTH.IsHaarMeasure] [μTH.IsMulRightInvariant]
    (μTG : Measure (glCentralizer (restrictionEmbedding b m γ))) [μTG.IsHaarMeasure]
    [μTG.IsMulRightInvariant]
    (νH : Measure (LeftQuotient (glCentralizer γ)))
    (νG : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b m γ))))
    (hνH : IsCompatible (glCentralizer γ) μH μTH νH)
    (hνG : IsCompatible (glCentralizer (restrictionEmbedding b m γ)) μG μTG νG)
    (hμ : Measure.map (restrictionCentralizerContinuousMulEquiv F E b γ hγ) μTH = μTG)
    (hMatch : inductionTransferFactor b κ σ e₀ γ *
        kappaOrbitalIntegral κ (restrictionEmbedding b m γ) νG φ = orbitalIntegral γ νH f) :
    KappaMatchAt b κ σ e₀ μG μH φ f γ := by
  intro μTH' _ _ μTG' _ _ νH' νG' hνH' hνG' hμ'
  let g := restrictionEmbedding b m γ
  let e := restrictionCentralizerContinuousMulEquiv F E b γ hγ
  have hCH := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id γ
  have hCG := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id g
  let : LocallyCompactSpace (glCentralizer γ) := hCH.locallyCompactSpace
  let : LocallyCompactSpace (glCentralizer g) := hCG.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer γ) := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (glCentralizer g) := IsEmbedding.subtypeVal.secondCountableTopology
  let : μTH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μTH
  let : μTG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μTG
  have hmap' : Measure.map e μTH' = μTG' :=
    centralizerHaar_eq_map_restriction F E b γ hγ μTH' μTG' hμ'
  let c := haarScalarFactor μTH' μTH
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure μTH' μTH
  have hScaleH : μTH' = c • μTH := isMulLeftInvariant_eq_smul μTH' μTH
  have hScaleG : μTG' = c • μTG := by
    rw [← hmap', hScaleH]
    have he : Measurable (fun t : glCentralizer γ => e t) := e.continuous.measurable
    exact (Measure.map_smul c (μ := μTH) he.aemeasurable).trans (congrArg (c • ·) hμ)
  have hQuotH := hνH.eq_smul_of_subgroup_smul hCH hνH' hScaleH
  have hQuotG := hνG.eq_smul_of_subgroup_smul hCG hνG' hScaleG
  rw [hQuotH, hQuotG, kappaOrbitalIntegral_smul_measure F,
    orbitalIntegral, twistedOrbitalIntegral_smul_measure] at hMatch
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  apply smul_right_injective ℂ hcR
  simpa only [Complex.real_smul, mul_left_comm] using hMatch

/-- The integral and topological comparisons for restriction of scalars with the
compact-volume-one Haar normalization. -/
def CyclicInductionNormalizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier] (d m : ℕ) (b : Module.Basis (Fin d) F.Carrier E.Carrier),
    IsClosedEmbedding (restrictionEmbedding b m) ∧
    ((∀ x : E.Carrier, LocalField.residueNormalizedAbsoluteValue E.Carrier x ≤ 1 ↔
      ∀ i, LocalField.residueNormalizedAbsoluteValue F.Carrier (b.repr x i) ≤ 1) →
    ∀ g : GeneralLinear m E.Carrier,
      restrictionEmbedding b m g ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin (m * d))
        F.canonicalTopologicalData.Integers ↔
      g ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin m) E.canonicalTopologicalData.Integers)

theorem cyclicInductionNormalization : CyclicInductionNormalizationStatement.{u, v} := by
  intro p _ F E _ _ _ d m b
  exact ⟨isClosedEmbedding_padicRestrictionEmbedding F E b,
    restrictionEmbedding_mem_integralSubgroup_iff F E b⟩

end Langlands.BaseChange
