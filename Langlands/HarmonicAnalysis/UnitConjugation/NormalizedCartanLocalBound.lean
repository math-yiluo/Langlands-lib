import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.HarmonicAnalysis.UnitConjugation.LieSemisimpleSliceNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedCartanSliceBound

/-! # Local Cartan bounds away from the central nilpotent translates -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory QuotientIntegration Set
open scoped _root_.Topology

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The full normalized Cartan bound in each algebra of strictly smaller dimension. -/
def SmallerNormalizedCartanBounds (n : ℕ) : Prop :=
  ∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B]
    [TopologicalSpace B] [IsModuleTopology F B] [MeasurableSpace Bˣ] [BorelSpace Bˣ],
    Module.finrank F B < n →
    haveI := IsModuleTopology.isTopologicalRing F B
    NormalizedCartanOrbitalBoundFor F B

variable {A : Type v} [Ring A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]

private theorem conj_mul_value (g : Aˣ) (a b : A) :
    conjugationHomeomorph g (a * b) = conjugationHomeomorph g a * conjugationHomeomorph g b := by
  simp [conjugationHomeomorph_apply, mul_assoc]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem mem_cartan_iff_conjugation (g : Aˣ) (x y : A) :
    y ∈ Subalgebra.centralizer F {x} ↔
      conjugationHomeomorph g y ∈ Subalgebra.centralizer F {conjugationHomeomorph g x} := by
  rw [IdempotentCentralizer.mem_centralizer_singleton_iff,
    IdempotentCentralizer.mem_centralizer_singleton_iff, ← conj_mul_value, ← conj_mul_value]
  exact (conjugationHomeomorph g).injective.eq_iff.symm

variable [FiniteDimensional F A] [IsModuleTopology F A]

omit [CharZero F] in
private theorem centralizer_le_of_stabilizer_units (z : A) (B : Subalgebra F A)
    (h : ∀ g ∈ conjugationCentralizer z, (g : A) ∈ B) : Subalgebra.centralizer F {z} ≤ B := by
  intro Y hY
  let : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  let φ (t : F) := (1 : A) + t • Y
  have hφ : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have hOpen : IsOpen {a : A | IsUnit a} :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)).isOpen_range
  have hφ₀ : φ 0 ∈ {a : A | IsUnit a} := by simp [φ]
  have hUnit : ∀ᶠ t in 𝓝 (0 : F), IsUnit (φ t) :=
    hφ.continuousAt.eventually (hOpen.mem_nhds hφ₀)
  let : (𝓝[≠] (0 : F)).NeBot := LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  obtain ⟨t, ht, ht₀⟩ := ((hUnit.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : F))).exists
  obtain ⟨u, hu⟩ := ht
  have hYZ := (IdempotentCentralizer.mem_centralizer_singleton_iff F).mp hY
  have huz : u ∈ conjugationCentralizer z := by
    rw [mem_conjugationCentralizer_iff, hu]
    simp only [φ, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hYZ]
  have hB := B.smul_mem (B.sub_mem (h u huz) B.one_mem) t⁻¹
  simpa only [hu, φ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (mem_compl_singleton_iff.mp ht₀),
    one_smul] using hB

variable [IsSemisimpleRing A] [T2Space A] [LocallyCompactSpace A] [TotallyDisconnectedSpace A]
  [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ] [T2Space Aˣ] [TotallyDisconnectedSpace Aˣ]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

set_option maxHeartbeats 800000 in
/-- Away from central nilpotent translates, the smaller-algebra bounds give a local
normalized bound on any fixed Cartan. The quotient and its Haar data are transported
through a single unit conjugation that places the parameter on the slice. -/
theorem locally_bounded_normalizedCartanOrbitals_offCentralNilpotent
    (hSmall : SmallerNormalizedCartanBounds.{u, v} F (Module.finrank F A))
    (x : A) (hC : ∀ y z : Subalgebra.centralizer F {x}, y * z = z * y)
    (s : Subalgebra.centralizer F {x})
    (hs : ∀ Z ∈ Subalgebra.center F A, ¬ IsNilpotent ((s : A) - Z))
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer x)))
    (hν : IsCompatible (conjugationCentralizer x) μG μH ν) :
    LocallyBoundedNormalizedCartanOrbitals F x hC ν s := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  obtain ⟨S, hS, hBss, hDim, U, _, hU, hΩ, hsΩ, hOpen, hInv, hInj, hTrans⟩ :=
    lieSemisimpleSliceNeighborhood F A (s : A) hs
  let B := Subalgebra.centralizer F ({S} : Set A)
  let : IsSemisimpleRing B := hBss
  let : IsModuleTopology F B := isModuleTopology_submodule B.toSubmodule
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : MeasurableSpace Bˣ := borel _
  let : BorelSpace Bˣ := ⟨rfl⟩
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  have hB : IsClosed (B : Set A) := Set.isClosed_centralizer {S}
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let : LocallyCompactSpace Bˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F B
  let : SecondCountableTopology Bˣ := hVal.isEmbedding.secondCountableTopology
  obtain ⟨g, _, ⟨y, hy, rfl⟩, hgs⟩ := mem_conjugationSaturation_iff.mp hsΩ
  let k := g⁻¹
  change conjugationHomeomorph g (y : A) = (s : A) at hgs
  have hks : conjugationHomeomorph k (s : A) = y.val := by
    rw [← hgs, ← conjugationHomeomorph_mul, show k * g = 1 by simp [k], conjugationHomeomorph_one]
  let x' := conjugationHomeomorph k x
  let C := Subalgebra.centralizer F ({x} : Set A)
  let C' := Subalgebra.centralizer F ({x'} : Set A)
  let eC : C ≃ₜ C' := (conjugationHomeomorph k).subtype (mem_cartan_iff_conjugation F k x)
  have heC (z : C) : (eC z : A) = conjugationHomeomorph k (z : A) := rfl
  have hC' (a b : C') : a * b = b * a := by
    obtain ⟨a, rfl⟩ := eC.surjective a
    obtain ⟨b, rfl⟩ := eC.surjective b
    apply Subtype.ext
    change (eC a : A) * (eC b : A) = (eC b : A) * (eC a : A)
    simp_rw [heC, ← conj_mul_value]
    exact congrArg _ (congrArg Subtype.val (hC a b))
  have hCy : y.val ∈ C' := hks ▸ (eC s).property
  have hCB : C' ≤ B := by
    apply le_trans ?_ (centralizer_le_of_stabilizer_units F y.val B fun u hu =>
      hTrans u y y hy hy (by
        rw [conjugationHomeomorph_eq_smul]
        exact (mem_conjugationCentralizer_iff_smul _ _).mp hu))
    intro a ha
    exact (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr
      (congrArg Subtype.val (hC' ⟨y.val, hCy⟩ ⟨a, ha⟩))
  have hUs : Subalgebra.inclusion hCB (eC s) ∈ U := by
    have hEq : Subalgebra.inclusion hCB (eC s) = y := Subtype.ext hks
    rwa [hEq]
  let H := conjugationCentralizer x
  let H' := conjugationCentralizer x'
  let eG := Langlands.Haar.conjugationContinuousMulEquiv k
  have heH (a : Aˣ) : eG a ∈ H' ↔ a ∈ H := by
    rw [← unit_mem_associativeCentralizer_iff (F := F) x', ← unit_mem_associativeCentralizer_iff (F := F) x]
    exact (mem_cartan_iff_conjugation F k x (a : A)).symm
  let eH := subgroupContinuousMulEquiv eG H H' heH
  let eQ : LeftQuotient H ≃ₜ LeftQuotient H' := Homeomorph.Quotient.congr eG.toHomeomorph (by
    intro a b
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ H ↔ eG b * (eG a)⁻¹ ∈ H'
    rw [← map_inv, ← map_mul, heH])
  let : MeasurableSpace (LeftQuotient H') := borel _
  let : BorelSpace (LeftQuotient H') := ⟨rfl⟩
  let μG' := μG.map eG
  let μH' := μH.map eH
  let ν' := ν.map eQ
  let : μG'.IsHaarMeasure := eG.isHaarMeasure_map μG
  let : μH'.IsHaarMeasure := eH.isHaarMeasure_map μH
  let : μH'.IsMulRightInvariant := isMulRightInvariant_map eH μH
  have hν' : IsCompatible H' μG' μH' ν' :=
    isCompatible_map_equiv eG H H' eH (fun _ => rfl) eQ (fun _ => rfl) μG μH ν hν
  have hLoc := locally_bounded_normalizedCartanOrbitals_of_slice F (S := S) (hSmall B hDim)
    hB U hU hΩ hOpen hInv hTrans (isCompl_centralizer_range_adjoint hS) hInj
    x' hCB hC' (eC s) hUs μG' μH' ν' hν'
  intro f
  let f' := Hecke.TestFunction.pullback (conjugationHomeomorph k⁻¹) f
  obtain ⟨b, hb₀, hb⟩ := hLoc f'
  refine ⟨b, hb₀, ?_⟩
  have hNhds : Tendsto eC (𝓝 s) (𝓝 (eC s)) := eC.continuous.continuousAt
  filter_upwards [hNhds.eventually hb] with z hz hzr
  have hz' : (eC z : A) ∈ regularSet F A := (conj_mem_regularSet_iff F k z.val).mpr hzr
  have hI : (∫ q, f' (cartanOrbitalPoint F x' hC' (q, eC z)) ∂ν') =
      ∫ q, f (cartanOrbitalPoint F x hC (q, z)) ∂ν := by
    rw [show (∫ q, f' (cartanOrbitalPoint F x' hC' (q, eC z)) ∂ν') =
        ∫ q, f' (cartanOrbitalPoint F x' hC' (eQ q, eC z)) ∂ν from
      integral_map_equiv eQ.toMeasurableEquiv _]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      change f (conjugationHomeomorph k⁻¹ (conjugationHomeomorph (eG a)⁻¹
        (conjugationHomeomorph k (z : A)))) = f (conjugationHomeomorph a⁻¹ (z : A))
      rw [← conjugationHomeomorph_mul, ← conjugationHomeomorph_mul]
      have he : k⁻¹ * (eG a)⁻¹ * k = a⁻¹ := by
        simp [eG, Langlands.Haar.conjugationContinuousMulEquiv, mul_assoc]
      rw [he]
  have hWeight : adjointEtaWeight F (eC z : A) = adjointEtaWeight F (z : A) := by
    simp only [heC, adjointEtaWeight, conjugationHomeomorph_apply, adjointEta_conj]
  calc
    _ = adjointEtaWeight F (eC z : A) * ‖∫ q, f' (cartanOrbitalPoint F x' hC' (q, eC z)) ∂ν'‖ :=
      congrArg₂ (fun a (w : ℂ) => a * ‖w‖) hWeight.symm hI.symm
    _ ≤ _ := hz hz'

end Langlands.HarmonicAnalysis.UnitConjugation
