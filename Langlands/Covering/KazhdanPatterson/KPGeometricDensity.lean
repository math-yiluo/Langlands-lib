import Langlands.Covering.KazhdanPatterson.KPCoverGlobalDensity
import Langlands.Covering.KazhdanPatterson.KPDensityInvariantImplications
import Langlands.Covering.KazhdanPatterson.KPDensityNonGoodOrbits
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection
import Langlands.Algebra.MatrixSplitDefect
import Langlands.HarmonicAnalysis.UnitConjugation.RegularMatrixProduct

/-! # The geometric equivalence in Kazhdan density for finite covers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Set _root_.Matrix MeasureTheory _root_.Topology _root_.Polynomial
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation JacquetLanglands QuotientIntegration TraceFormula
open NormalizedTwoCocycle.Extension (projection inl)
open HarmonicAnalysis.Distribution (conjugationDifferenceSpan IsAntiGenuine)
open scoped TensorProduct

attribute [local instance] trivialCoefficientAction

section Regularity

universe u


/-- The diagonal description of the regular set after scalar extension gives
separability of the characteristic polynomial in the matrix algebra. -/
theorem kpCharpoly_separable_of_mem_regularSet {F : Type u} [Field F] {n : ℕ}
    {x : Matrix (Fin n) (Fin n) F} (hx : x ∈ regularSet F (Matrix (Fin n) (Fin n) F)) : x.charpoly.Separable := by
  classical
  let E := AlgebraicClosure F
  let xE := (1 : E) ⊗ₜ[F] x
  let e : E ⊗[F] Matrix (Fin n) (Fin n) F ≃ₐ[E] Matrix (Fin n) (Fin n) E := CentralSimple.matrixBaseChangeChart
  let e' := e.trans (AlgEquiv.funUnique E Unit (Matrix (Fin n) (Fin n) E)).symm
  obtain ⟨a, φ, ha, hφ⟩ :=
    (regularMatrixProduct E (E ⊗[F] Matrix (Fin n) (Fin n) F) Unit (fun _ => n) e').2 xE
      ((regularScalarExtension F E (Matrix (Fin n) (Fin n) F)).2 x |>.mpr hx)
  let ψ := e.symm.trans (φ.trans (AlgEquiv.funUnique E Unit (Matrix (Fin n) (Fin n) E)))
  have he : e xE = x.map (algebraMap F E) := by
    simp [e, xE, CentralSimple.matrixBaseChangeChart_tmul]
  have hψ : ψ (x.map (algebraMap F E)) = diagonal (a ()) := by
    rw [← he]
    change (AlgEquiv.funUnique E Unit (Matrix (Fin n) (Fin n) E)) (φ (e.symm (e xE))) = _
    rw [AlgEquiv.symm_apply_apply, hφ]
    rfl
  let P := x.charpoly
  have hq : aeval (diagonal (a ())) (P.map (algebraMap F E)) = 0 := by
    rw [← hψ]
    refine (aeval_algHom_apply (R := E) ψ.toAlgHom _ _).trans ?_
    change ψ (aeval (x.map (algebraMap F E)) (x.charpoly.map (algebraMap F E))) = 0
    rw [← Matrix.charpoly_map, Matrix.aeval_self_charpoly, map_zero]
  have hroot (i : Fin n) : a () i ∈ P.rootSet E := by
    apply (Matrix.charpoly_monic x).mem_rootSet.mpr
    rw [aeval_eq_aeval_map (T := E) (φ := algebraMap F E) (RingHom.id_comp _)]
    have h := aeval_algHom_apply (diagonalAlgHom (n := Fin n) E) (a ())
      (P.map (algebraMap F E))
    rw [diagonalAlgHom_apply, hq] at h
    have hentry := congrArg (fun m : Matrix (Fin n) (Fin n) E => m i i) h
    simpa [diagonalAlgHom_apply, aeval_pi_apply] using hentry.symm
  let j (i : Fin n) : P.rootSet E := ⟨a () i, hroot i⟩
  have hl := Fintype.card_le_of_injective j (fun _ _ h => ha () (congrArg Subtype.val h))
  rw [Fintype.card_fin] at hl
  refine (card_rootSet_eq_natDegree_iff_of_splits (Matrix.charpoly_monic x).ne_zero
    (IsAlgClosed.splits (P.map (algebraMap F E)))).mp (le_antisymm ?_ ?_)
  · rw [Set.fintypeCard_eq_ncard]
    exact ncard_rootSet_le P E
  · simpa only [P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using hl
end Regularity

/-- The good regular orbital condition, with all compatible measures for a fixed
ambient measure. -/
def KPGoodRegularOrbitalVanishing {F E : Type*} [Field F] {r : ℕ} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E]
    (π : E →* GeneralLinear r F) (μ : Measure E) (f : SchwartzBruhat E) : Prop :=
  ∀ y : E, IsRegularSemisimple (π y) → IsGoodCoverElement π y →
    let C := twistedCentralizer (MonoidHom.id E) y
    letI : MeasurableSpace (LeftQuotient C) := borel _
    letI : BorelSpace (LeftQuotient C) := ⟨rfl⟩
    ∀ (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
      (ν : Measure (LeftQuotient C)), IsCompatible C μ μC ν → orbitalIntegral y ν f = 0

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

omit [CharZero F] in
/-- For an anti-genuine test function, vanishing on good regular lifts suffices
for the regular orbital vanishing condition on the whole cover. -/
theorem kpRegularOrbitalVanishing_of_good :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace σ.Extension := borel _
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) (f : SchwartzBruhat σ.Extension),
      IsAntiGenuine (inl σ) ε.val f → KPGoodRegularOrbitalVanishing (projection σ) μ f →
      KPRegularOrbitalVanishing F (projection σ) μ f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ f hf hgood y hy C μC _ _ ν hν
  by_cases hg : IsGoodCoverElement (projection σ) y
  · exact hgood y (kpCharpoly_separable_of_mem_regularSet hy) hg μC ν hν
  have hC : IsClosed (C : Set σ.Extension) := by
    change IsClosed {g : σ.Extension | g⁻¹ * y * g = y}
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  have : μC.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μC
  let : MeasurableSpace (LeftQuotient C) := borel _
  let : BorelSpace (LeftQuotient C) := ⟨rfl⟩
  have : ν.Regular := hν.regular
  exact antiGenuine_orbitalIntegral_eq_zero_of_not_good σ ε y hg μC ν hν.nonzero hν.right_invariant f hf

/-- The equivalence of the conjugation difference and orbital conditions in
Kazhdan density, for any locally split central extension by roots of unity. -/
theorem kpMem_conjugationDifferenceSpan_iff_goodRegularOrbitalVanishing
    (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace σ.Extension := borel _
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat σ.Extension),
      IsAntiGenuine (inl σ) ε.val f →
      ((f : σ.Extension → ℂ) ∈ conjugationDifferenceSpan (fun h => IsAntiGenuine (inl σ) ε.val h) ↔
        KPGoodRegularOrbitalVanishing (projection σ) μ f) := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ f hf
  constructor
  · intro h y hy hg C μC _ _ ν hν
    let : MeasurableSpace (LeftQuotient C) := borel _
    let : BorelSpace (LeftQuotient C) := ⟨rfl⟩
    have : ν.Regular := hν.regular
    exact kpGoodRegularOrbitalIntegral_eq_zero_of_mem_conjugationDifferenceSpan σ D y hy hg ν
      hν.right_invariant _ f h
  · intro h
    have hc : (inl σ).range ≤ Subgroup.center σ.Extension := by
      rintro _ ⟨a, rfl⟩
      exact σ.inl_mem_center a
    let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
    apply (HarmonicAnalysis.Distribution.mem_conjugationDifferenceSpan_antiGenuine_iff (inl σ) ε.val hc f hf).mpr
    exact kpDistribution_eq_zero_of_regularOrbitalVanishing σ D hr hn μ f
      (kpRegularOrbitalVanishing_of_good σ D ε μ f hf h)

end Langlands.KazhdanPatterson
