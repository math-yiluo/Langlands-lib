import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.HarmonicAnalysis.Distribution.PrincipalDistributionDescent
import Langlands.HarmonicAnalysis.Distribution.SupportedDescentCovarianceProof
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.UnitConjugation.ClopenDensityGluing
import Langlands.HarmonicAnalysis.UnitConjugation.LieSemisimpleSliceNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalConvergence
import Langlands.HarmonicAnalysis.UnitConjugation.SliceRegularSet
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupDensityOffCentralNilpotentStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupLieSliceOrbitalVanishing
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalVanishingTransport
import Langlands.HarmonicAnalysis.UnitConjugation.UnitGroupUnimodularity

/-! # Semisimple descent of regular subgroup orbital density -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure Set _root_.Topology

universe u v

section Slice

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  (B : Subalgebra F A) [IsSemisimpleRing B] [IsTopologicalRing B] (Γ : Subgroup Aˣ) (U : Set B)

local notation "Ω" => subgroupSliceSaturation B Γ U

private theorem annihilates_on_subgroup_slice_saturation
    (hΓ : IsOpen (Γ : Set Aˣ)) [Γ.FiniteIndex] (hcomm : commutator Aˣ ≤ Γ)
    (hB : IsClosed (B : Set A)) (hU : IsClopen U) (hΩ : IsClopen Ω)
    (hOpen : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val))
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B)
    (hReg : ∀ x ∈ U, x ∈ regularSet F B → x.val ∈ regularSet F A)
    (hSmall : SubgroupRegularOrbitalDensityFor F (A := B)) (T : Distribution A)
    (hT : IsSubgroupConjugationInvariant Γ T)
    (f : SchwartzBruhat A) (hf : support (f : A → ℂ) ⊆ Ω)
    (hVan : RegularSubgroupOrbitalVanishing F Γ f) : T f = 0 := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace A :=
    (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : IsModuleTopology F B := isModuleTopology_submodule B.toSubmodule
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology ↥(B : Set A))
  let : LocallyCompactSpace U := hU.2.locallyCompactSpace
  let : MeasurableSpace Bˣ := borel _
  let : BorelSpace Bˣ := ⟨rfl⟩
  have hValA := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have hValB := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  let : LocallyCompactSpace Aˣ := hValA.locallyCompactSpace
  let : LocallyCompactSpace Bˣ := hValB.locallyCompactSpace
  let : SecondCountableTopology Aˣ := hValA.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Bˣ := hValB.isEmbedding.secondCountableTopology
  let : TotallyDisconnectedSpace Aˣ := hValA.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let L := sliceUnitSubgroup B Γ
  have hL : IsOpen (L : Set Bˣ) := isOpen_sliceUnitSubgroup B Γ hΓ
  have hLcomm : commutator Bˣ ≤ L := by
    change commutator Bˣ ≤ Γ.comap (Units.map B.val.toMonoidHom)
    rw [← Subgroup.map_le_iff_le_comap, map_commutator_eq]
    exact (Subgroup.commutator_mono le_top le_top).trans hcomm
  have hLfin : L.FiniteIndex :=
    inferInstanceAs ((Γ.comap (Units.map B.val.toMonoidHom)).FiniteIndex)
  let : Γ.Normal := Subgroup.Normal.of_commutator_le _ hcomm
  let : LocallyCompactSpace Γ := hΓ.locallyCompactSpace
  let : MeasurableSpace Γ := borel _
  let : BorelSpace Γ := ⟨rfl⟩
  let : MeasurableSpace L := borel _
  let : BorelSpace L := ⟨rfl⟩
  let μG : Measure Aˣ := haar
  let μH : Measure Bˣ := haar
  let : μG.IsMulRightInvariant := unitGroupUnimodularity F A μG
  let : μH.IsMulRightInvariant := unitGroupUnimodularity F B μH
  let : μG.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μG
  let μΓ := μG.comap Γ.subtype
  let μL := μH.comap L.subtype
  let : μΓ.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) μG hΓ.isOpenEmbedding_subtypeVal
  let : μL.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) μH hL.isOpenEmbedding_subtypeVal
  let : μΓ.IsMulRightInvariant :=
    Measure.IsMulRightInvariant.comap μG hΓ.isOpenEmbedding_subtypeVal.measurableEmbedding
  let : μL.IsMulRightInvariant :=
    Measure.IsMulRightInvariant.comap μH hL.isOpenEmbedding_subtypeVal.measurableEmbedding
  obtain ⟨P, hSurj, hP⟩ := exists_subgroupLieSlicePrincipalAveraging B Γ U hB hΓ hOpen hInv hTransport μL
  let D := Distribution.restrictOpen hΩ.2 T
  let α := subgroupConjugationHomeomorphOn (subgroupSliceSaturation_invariant B Γ U)
  let β (g : L) := conjugationHomeomorphOn U hInv g.val
  have hD (g : Γ) : Distribution.pushforward (α g) D = D := by
    ext a
    rw [Distribution.pushforward_apply]
    change T (SchwartzBruhat.extendZero hΩ.2 (Hecke.TestFunction.pullback (α g) a)) =
      T (SchwartzBruhat.extendZero hΩ.2 a)
    rw [SchwartzBruhat.extendZero_pullback hΩ.2 (conjugationHomeomorph g.val) (α g) (fun _ => rfl)]
    exact (isSubgroupConjugationInvariant_iff Γ T).mp hT g.val g.property _
  obtain ⟨R, hR, hEval⟩ := Distribution.exists_principalDescendedDistribution
    (sliceUnitSubgroupHom B Γ) α β
    (fun g h y => Subtype.ext (conjugationHomeomorph_mul g.val h.val y.val))
    (subgroupSliceConjugationToSaturation B Γ U) (subgroupSliceConjugationToSaturation_surjective B Γ U)
    (fun k g y => Subtype.ext (conjugationHomeomorph_mul k.val g.val y.val.val))
    μΓ μL P hP D hD
  let R₀ := Distribution.clopenCutoff hU Subset.rfl R
  have hR₀ : IsSubgroupConjugationInvariant L R₀ := by
    intro g hg
    let k : L := ⟨g, hg⟩
    change Distribution.pushforward (conjugationHomeomorph g)
      (Distribution.clopenCutoff hU Subset.rfl R) = R₀
    rw [(Distribution.clopenCutoff_spec hU Subset.rfl R).2.2
      (conjugationHomeomorph g) (β k) (fun _ => rfl)
      (fun x => (conjugation_mem_iff_of_subgroup_invariant (Γ := L) (fun h => hInv h.val) k x).symm),
      hR]
  obtain ⟨a, ha⟩ := hSurj (SchwartzBruhat.restrictClosed hΩ.1 f)
  have hfP : SchwartzBruhat.extendZero hΩ.2 (P a) = f := by
    ext x
    by_cases hx : x ∈ Ω
    · rw [SchwartzBruhat.extendZero_apply_of_mem hΩ.2 _ hx, ha, SchwartzBruhat.restrictClosed_apply]
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem hΩ.2 _ hx]
      exact (notMem_support.mp fun h => hx (hf h)).symm
  let b := Distribution.partialApplyFst (Distribution.ofMeasure μΓ) a
  have hVanB : RegularSubgroupOrbitalVanishing F L (SchwartzBruhat.extendZero hU.2 b) :=
    regularSubgroupOrbitalVanishing_of_principalSliceAveraging B Γ U hΓ hU hΩ hInv hTransport hReg
      (regularOrbitalConvergence (F := F) (A := A)) μG μΓ rfl μL P hP a (hfP ▸ hVan)
  have hZero := hSmall L hL hLfin hLcomm (SchwartzBruhat.extendZero hU.2 b) hVanB R₀ hR₀
  rw [← hfP]
  change D (P a) = 0
  rw [hEval]
  exact ((Distribution.clopenCutoff_spec hU Subset.rfl R).2.1 hU.2 b
    (fun y _ => y.property)).symm.trans hZero

end Slice

/-- Smaller-algebra density supplies clopen subgroup-invariant domains of density
away from the central nilpotent translates. -/
def LieAlgebraSubgroupSemisimpleDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
      Module.finrank F B < Module.finrank F A → SubgroupRegularOrbitalDensityFor F (A := B)) →
    ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
      haveI := IsModuleTopology.isTopologicalRing F A
      ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
        ∀ X₀ : A, (∀ Z ∈ Subalgebra.center F A, ¬ IsNilpotent (X₀ - Z)) →
          ∃ V : Set A, IsClopen V ∧ X₀ ∈ V ∧
            (∀ u ∈ Γ, ∀ X : A, conjugationHomeomorph u X ∈ V ↔ X ∈ V) ∧
            ∀ (T : Distribution A), IsSubgroupConjugationInvariant Γ T →
              ∀ (f : SchwartzBruhat A), support (f : A → ℂ) ⊆ V →
                RegularSubgroupOrbitalVanishing F Γ f → T f = 0

theorem lieAlgebraSubgroupSemisimpleDescent : LieAlgebraSubgroupSemisimpleDescentStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ ih _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  intro Γ hΓ hfin hcomm X₀ hX₀
  let : Γ.FiniteIndex := hfin
  let : Γ.Normal := Subgroup.Normal.of_commutator_le _ hcomm
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  obtain ⟨S, hS, hBss, hDim, U, hU, hΩ, hXU, hOpen, hInv, hInj, hTransport⟩ :=
    exists_lieSemisimpleSliceNeighborhood_mem F A X₀ hX₀
  let B := Subalgebra.centralizer F {S}
  let : IsSemisimpleRing B := hBss
  let : IsModuleTopology F B := isModuleTopology_submodule B.toSubmodule
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  have hB : IsClosed (B : Set A) := Set.isClosed_centralizer {S}
  have hCompl := isCompl_centralizer_range_adjoint hS
  obtain ⟨x, hx, rfl⟩ := hXU
  have hReg := sliceRegularSet F A S hCompl U ⟨x, hx⟩ hU.2 hΩ.2 hInj
  have hΩΓ := isClopen_subgroupSliceSaturation B Γ U hΓ hΩ hOpen hInv hTransport
  refine ⟨_, hΩΓ, ⟨(1, ⟨x, hx⟩), by simp⟩, ?_, ?_⟩
  · intro u hu X
    exact conjugation_mem_iff_of_subgroup_invariant (subgroupSliceSaturation_invariant B Γ U) ⟨u, hu⟩ X
  · exact annihilates_on_subgroup_slice_saturation F B Γ U hΓ hcomm hB hU hΩΓ hOpen hInv hTransport
      (fun y hy => (hReg y hy).mpr) (ih B hDim)

/-- Smaller-algebra density implies subgroup orbital density for tests vanishing
on all central nilpotent translates. -/
theorem lieAlgebraSubgroupDensityOffCentralNilpotent :
    LieAlgebraSubgroupDensityOffCentralNilpotentStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ ih _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  intro Γ hΓ hfin hcomm f hVan hOff T hT
  let : Γ.Normal := Subgroup.Normal.of_commutator_le _ hcomm
  apply clopenDensityGluing_of_cutoffs (RegularSubgroupOrbitalVanishing F Γ) f T hVan
  intro x hx
  have hX (Z : A) (hZ : Z ∈ Subalgebra.center F A) : ¬ IsNilpotent (x - Z) :=
    fun hn => hx (hOff Z hZ x hn)
  obtain ⟨V, hV, hxV, hInv, hZero⟩ :=
    lieAlgebraSubgroupSemisimpleDescent F A ih Γ hΓ hfin hcomm x hX
  exact ⟨V, hV, hxV, fun _ hg => ⟨hg.clopenCutoff hΓ hV hInv,
    hg.clopenCutoff hΓ hV.compl fun u hu X => (hInv u hu X).not⟩, hZero T hT⟩

end Langlands.HarmonicAnalysis.UnitConjugation
