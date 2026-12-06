import Langlands.BaseChange.CyclicProductConcordance
import Langlands.BaseChange.SemisimpleOrbitClosed
import Langlands.BaseChange.TwistedCharacter.CyclicNormAdjointSemisimple
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Orbital transfer in cyclic product coordinates at semisimple norms -/

noncomputable section

open MeasureTheory Topology
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H :=
  Subtype.borelSpace (· ∈ H)

variable {F L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [CharZero L] [Algebra F L]
  [TopologicalSpace L] [IsTopologicalRing L] [IsModuleTopology F L]
  {n d : ℕ} {τ : L ≃ₐ[F] L}

/-- A semisimple cyclic norm makes the twisted orbit a closed embedded quotient. -/
theorem isClosedEmbedding_twistedOrbitFunction_of_semisimpleNorm
    (hτ : IsCyclicAlgebra τ d) (y : GeneralLinear n L)
    (hN : HasSemisimpleCyclicNorm τ d y) :
    IsClosedEmbedding (twistedOrbitFunction (entrywiseAut τ n) y id) := by
  let : Module.Finite F L := hτ.1
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.secondCountableTopology F
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : T2Space L := (finiteAlgebraTopology F L).1
  let : T2Space (Matrix (Fin n) (Fin n) L) := inferInstanceAs (T2Space (Fin n → Fin n → L))
  let : LocallyCompactSpace (GeneralLinear n L) :=
    (generalLinear_isLocallyProfinite_of_finiteAlgebra (F := F) (E := L) n).locallyCompactSpace
  let : SecondCountableTopology (GeneralLinear n L) :=
    generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := L) n
  let N := cyclicNorm τ d y
  let P := minpoly L N.val
  have hP : P.Separable := PerfectField.separable_iff_squarefree.mpr
    (by simpa only [P, Matrix.minpoly_toLin'] using hN.minpoly_squarefree)
  have hc := isClosed_range_unitConj_of_separable (isOpen_range_matrixUnits F L n)
    N P hP (minpoly.aeval L N.val)
  exact isClosedEmbedding_twistedOrbitFunction_id (entrywiseAut τ n)
    (continuous_entrywiseAut τ n) y
    (isClosed_range_cyclicTwistedConj_of_closedNorm hτ y hc)

section Transfer

variable {E : Type*} [CommRing E] [Algebra F E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsModuleTopology F E] {m : ℕ} {σ : E ≃ₐ[F] E}
variable (c : E ≃ₐ[F] (Fin (m + 1) → L)) (hc : Continuous c) (hc' : Continuous c.symm)
variable (hshift : ∀ (x : E) (i : Fin m), c (σ x) i.castSucc = c x i.succ)
  (hwrap : ∀ x : E, c (σ x) (Fin.last m) = τ (c x 0))
variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  [MeasurableSpace (GeneralLinear n L)] [BorelSpace (GeneralLinear n L)]

local notation "H" => GeneralLinear n E
local notation "G" => GeneralLinear n L
local notation "κ" => cyclicProductGLCoordinates (n := n) c hc hc'

/-- The field test obtained by integrating the chart test along the fibers of the ordered
product. It depends only on the test and the ambient field measure. -/
def cyclicProductFieldTest [T2Space L] (μ : Measure G) (f : SchwartzBruhat H) : SchwartzBruhat G :=
  let k := κ
  let Φ := SchwartzBruhat.compLeftInverse f k.symm k k.symm.continuous k.continuous k.apply_symm_apply
  ⟨splitFiberIntegral μ Φ, splitFiberIntegral_mem_schwartzBruhat μ Φ⟩

include hshift hwrap in
/-- At a semisimple norm, the field test has the same twisted orbital integral as the chart
test when the field stabilizer measure is the pushforward in cyclic product coordinates. -/
theorem exists_cyclicProductFieldQuotient [T2Space L]
    (hτ : IsCyclicAlgebra τ d) (μ : Measure G) [μ.IsHaarMeasure] (μE : Measure H)
    (hκ : MeasurePreserving κ μE (Measure.pi fun _ : Fin (m + 1) => μ))
    (δ : H) (hN : HasSemisimpleCyclicNorm τ d (List.ofFn (κ δ)).prod)
    (μC : Measure (sigmaCentralizer σ n δ)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (νC : Measure (LeftQuotient (sigmaCentralizer σ n δ)))
    (hC : IsCompatible (sigmaCentralizer σ n δ) μE μC νC)
    (f : SchwartzBruhat H) :
    let y := (List.ofFn (κ δ)).prod
    let Z := sigmaCentralizer τ n y
    let e : sigmaCentralizer σ n δ ≃ₜ* Z :=
      cyclicProductCentralizerEquiv κ (entrywiseAut σ n) (entrywiseAut τ n)
      (cyclicProductGLCoordinates_shift c hc hc' hshift)
      (cyclicProductGLCoordinates_wrap c hc hc' hwrap) δ
    let μZ : Measure Z := Measure.map e μC
    letI : μZ.IsMulRightInvariant :=
      isMulRightInvariant_map («G» := sigmaCentralizer σ n δ) (G' := Z) e μC
    ∃ νZ : Measure (LeftQuotient Z), IsCompatible Z μ μZ νZ ∧
      twistedOrbitalIntegral (entrywiseAut σ n) δ νC f =
        twistedOrbitalIntegral (entrywiseAut τ n) y νZ (cyclicProductFieldTest c hc hc' μ f) := by
  let : Module.Finite F L := hτ.1
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.secondCountableTopology F
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : LocallyCompactSpace G :=
    (generalLinear_isLocallyProfinite_of_finiteAlgebra (F := F) (E := L) n).locallyCompactSpace
  let : SecondCountableTopology G :=
    generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := L) n
  let σG := (entrywiseAut σ n).toMonoidHom
  let τG := (entrywiseAut τ n).toMonoidHom
  let y := (List.ofFn (κ δ)).prod
  let Z := sigmaCentralizer τ n y
  have hshiftG (x : H) (i : Fin m) : κ (σG x) i.castSucc = κ x i.succ :=
    cyclicProductGLCoordinates_shift c hc hc' hshift x i
  have hwrapG (x : H) : κ (σG x) (Fin.last m) = τG (κ x 0) :=
    cyclicProductGLCoordinates_wrap c hc hc' hwrap x
  let e : sigmaCentralizer σ n δ ≃ₜ* Z :=
    cyclicProductCentralizerEquiv κ σG τG hshiftG hwrapG δ
  let μZ : Measure Z := Measure.map e μC
  let : μZ.IsHaarMeasure := e.isHaarMeasure_map μC
  let : μZ.IsMulRightInvariant := isMulRightInvariant_map e μC
  have he : MeasurePreserving e μC μZ := ⟨e.continuous.measurable, rfl⟩
  have hτG : Continuous τG := continuous_entrywiseAut τ n
  have hσG : Continuous σG := continuous_entrywiseAut σ n
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : μ.InnerRegular := inferInstance
  let : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant L n μ
  have hclosed : IsClosed (Z : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul hτG) continuous_const
  let : LocallyCompactSpace Z := hclosed.locallyCompactSpace
  let : TopologicalSpace.PseudoMetrizableSpace G := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace Z :=
    hclosed.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.pseudoMetrizableSpace
  let : μZ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μZ
  obtain ⟨νZ, hνZ⟩ := compatibleMeasureExists Z hclosed μ μZ
  refine ⟨νZ, hνZ, ?_⟩
  let k := κ
  let Φ := SchwartzBruhat.compLeftInverse f k.symm k k.symm.continuous k.continuous k.apply_symm_apply
  have hΦ : (fun x => Φ (κ x)) = (f : H → ℂ) := by
    funext x
    exact congrArg f (k.symm_apply_apply x)
  have hOrb : IsClosedEmbedding (twistedOrbitFunction τG y id) :=
    isClosedEmbedding_twistedOrbitFunction_of_semisimpleNorm hτ y hN
  have h :=
    @cyclicProductOrbitalIntegral_eq_splitFiberIntegral H _ _ _ _ _ G _ _ _ _ _ _ _ _ m κ σG τG
      hshiftG hwrapG δ hσG hτG μ _ μE hκ μC
      (inferInstanceAs μC.IsHaarMeasure) (inferInstanceAs μC.IsMulRightInvariant)
      μZ (inferInstanceAs μZ.IsHaarMeasure) (inferInstanceAs μZ.IsMulRightInvariant)
      νC νZ hC hνZ he hOrb Φ Φ.continuous Φ.hasCompactSupport
  rw [hΦ] at h
  exact h

end Transfer

end Langlands.BaseChange
