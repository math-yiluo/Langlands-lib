import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.HarmonicAnalysis.Distribution.PrincipalDistributionDescent
import Langlands.HarmonicAnalysis.Distribution.SupportedDescentCovarianceProof
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.UnitConjugation.ClopenDensityGluing
import Langlands.HarmonicAnalysis.UnitConjugation.DensityOffCentralNilpotentStatement
import Langlands.HarmonicAnalysis.UnitConjugation.LieSemisimpleSliceNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.LieSliceOrbitalVanishing
import Langlands.HarmonicAnalysis.UnitConjugation.SliceRegularSet
import Langlands.HarmonicAnalysis.UnitConjugation.UnitGroupUnimodularity

/-! # Semisimple descent of regular orbital density on the Lie algebra -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure Set _root_.Topology

universe u v

private theorem conjugation_mem_iff {R : Type v} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] {V : Set R}
    (hInv : ∀ g : Rˣ, ∀ x ∈ V, conjugationHomeomorph g x ∈ V)
    (g : Rˣ) (x : R) :
    conjugationHomeomorph g x ∈ V ↔ x ∈ V := by
  refine ⟨fun h => ?_, hInv g x⟩
  have h' := hInv g⁻¹ (conjugationHomeomorph g x) h
  rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at h'

section Slice

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  (B : Subalgebra F A) [IsSemisimpleRing B] [IsTopologicalRing B] (U : Set B)

local notation "Ω" => conjugationSaturation (Subtype.val '' U : Set A)

private theorem annihilates_on_slice_saturation
    (hB : IsClosed (B : Set A)) (hU : IsClopen U) (hΩ : IsClopen Ω)
    (hOpen : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val))
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B)
    (hReg : ∀ x ∈ U, x ∈ regularSet F B → x.val ∈ regularSet F A)
    (hSmall : RegularOrbitalDensityFor F B) (T : Distribution A) (hT : IsConjugationInvariant T)
    (f : SchwartzBruhat A) (hf : support (f : A → ℂ) ⊆ Ω) (hVan : RegularOrbitalVanishing F A f) :
    T f = 0 := by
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
  let μG : Measure Aˣ := haar
  let μH : Measure Bˣ := haar
  let : μG.IsMulRightInvariant := unitGroupUnimodularity F A μG
  let : μH.IsMulRightInvariant := unitGroupUnimodularity F B μH
  let : μG.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μG
  obtain ⟨P, hSurj, hP⟩ := exists_lieSlicePrincipalAveraging B U hB hOpen hInv hTransport μH
  let D := Distribution.restrictOpen hΩ.2 T
  let α := conjugationHomeomorphOn Ω (fun g _ h => conjugationSaturation_invariant _ g h)
  let β := conjugationHomeomorphOn U hInv
  have hD (g : Aˣ) : Distribution.pushforward (α g) D = D := by
    ext a
    rw [Distribution.pushforward_apply]
    change T (SchwartzBruhat.extendZero hΩ.2 (Hecke.TestFunction.pullback (α g) a)) =
      T (SchwartzBruhat.extendZero hΩ.2 a)
    rw [SchwartzBruhat.extendZero_pullback hΩ.2 (conjugationHomeomorph g) (α g) (fun _ => rfl)]
    exact (isConjugationInvariant_iff T).mp hT g _
  obtain ⟨R, hR, hEval⟩ := Distribution.exists_principalDescendedDistribution
    (Units.map B.val.toMonoidHom) α β
    (fun g h y => Subtype.ext (conjugationHomeomorph_mul g h y.val))
    (sliceConjugationToSaturation B U) (sliceConjugationToSaturation_surjective B U)
    (sliceConjugationToSaturation_mul B U) μG μH P hP D hD
  let R₀ := Distribution.clopenCutoff hU Subset.rfl R
  have hR₀ : IsConjugationInvariant R₀ := by
    intro g
    change Distribution.pushforward (conjugationHomeomorph g)
      (Distribution.clopenCutoff hU Subset.rfl R) = R₀
    rw [(Distribution.clopenCutoff_spec hU Subset.rfl R).2.2
      (conjugationHomeomorph g) (β g) (fun _ => rfl)
      (fun x => (conjugation_mem_iff hInv g x).symm), hR]
  obtain ⟨a, ha⟩ := hSurj (SchwartzBruhat.restrictClosed hΩ.1 f)
  have hfP : SchwartzBruhat.extendZero hΩ.2 (P a) = f := by
    ext x
    by_cases hx : x ∈ Ω
    · rw [SchwartzBruhat.extendZero_apply_of_mem hΩ.2 _ hx, ha, SchwartzBruhat.restrictClosed_apply]
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem hΩ.2 _ hx]
      exact (notMem_support.mp fun h => hx (hf h)).symm
  let b := Distribution.partialApplyFst (Distribution.ofMeasure μG) a
  have hVanB : RegularOrbitalVanishing F B (SchwartzBruhat.extendZero hU.2 b) :=
    regularOrbitalVanishing_of_principalSliceAveraging B U hU hΩ hInv hTransport hReg μG μH P
      hSurj hP a (hfP ▸ hVan)
  have hZero := hSmall (SchwartzBruhat.extendZero hU.2 b) hVanB R₀ hR₀
  rw [← hfP]
  change D (P a) = 0
  rw [hEval]
  exact ((Distribution.clopenCutoff_spec hU Subset.rfl R).2.1 hU.2 b
    (fun y _ => y.property)).symm.trans hZero

end Slice

/-- Assuming density for smaller semisimple algebras, every point away from the central
nilpotent translates has a clopen invariant neighbourhood on which density holds. -/
def LieAlgebraSemisimpleDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
      Module.finrank F B < Module.finrank F A → RegularOrbitalDensityFor F B) →
    ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
      haveI := IsModuleTopology.isTopologicalRing F A
      ∀ X₀ : A, (∀ Z ∈ Subalgebra.center F A, ¬ IsNilpotent (X₀ - Z)) →
        ∃ V : Set A, IsClopen V ∧ X₀ ∈ V ∧
          (∀ (g : Aˣ) (x : A), conjugationHomeomorph g x ∈ V ↔ x ∈ V) ∧
          ∀ (T : Distribution A), IsConjugationInvariant T →
            ∀ (f : SchwartzBruhat A), support (f : A → ℂ) ⊆ V →
              RegularOrbitalVanishing F A f → T f = 0

theorem lieAlgebraSemisimpleDescent : LieAlgebraSemisimpleDescentStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ ih _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  intro X₀ hX₀
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  obtain ⟨S, hS, hBss, hDim, U, hne, hU, hΩ, hXΩ, hOpen, hInv, hInj, hTransport⟩ :=
    lieSemisimpleSliceNeighborhood F A X₀ hX₀
  let B := Subalgebra.centralizer F {S}
  let : IsSemisimpleRing B := hBss
  let : IsModuleTopology F B := isModuleTopology_submodule B.toSubmodule
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  have hB : IsClosed (B : Set A) := Set.isClosed_centralizer {S}
  have hCompl := isCompl_centralizer_range_adjoint hS
  have hReg := sliceRegularSet F A S hCompl U hne hU.2 hΩ.2 hInj
  refine ⟨_, hΩ, hXΩ, conjugation_mem_iff (fun g _ h => conjugationSaturation_invariant _ g h), ?_⟩
  exact annihilates_on_slice_saturation F B U hB hU hΩ hOpen hInv hTransport
    (fun x hx => (hReg x hx).mpr) (ih B hDim)

/-- Density on tests vanishing on the central nilpotent translates follows from
the smaller-algebra density hypothesis by gluing the clopen descent domains. -/
theorem lieAlgebraDensityOffCentralNilpotent : LieAlgebraDensityOffCentralNilpotentStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ ih _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  intro f hVan hOff T hT
  apply clopenDensityGluing F A f T hVan
  intro x hx
  have hX (Z : A) (hZ : Z ∈ Subalgebra.center F A) : ¬ IsNilpotent (x - Z) :=
    fun hn => hx (hOff Z hZ x hn)
  obtain ⟨V, hV, hxV, hInv, hZero⟩ := lieAlgebraSemisimpleDescent F A ih x hX
  exact ⟨V, hV, hxV, hInv, hZero T hT⟩

end Langlands.HarmonicAnalysis.UnitConjugation
