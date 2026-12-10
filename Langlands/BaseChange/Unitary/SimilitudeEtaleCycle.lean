import Langlands.BaseChange.Unitary.SimilitudeSplitTensorMatching
import Langlands.BaseChange.CyclicProductConcordance

/-! # Cycle coordinates and spherical Haar for the unramified coefficient algebra -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology

namespace Langlands.BaseChange.Unitary

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

namespace UnramifiedEtaleCoordinates

variable (E : UnramifiedEtaleCoordinates F)

theorem componentIsModuleTopology (i : E.I) : IsModuleTopology F (E.B i) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : ContinuousSMul F (E.B i) := by
    constructor
    simp only [Algebra.smul_def]
    exact ((E.continuous_componentAlgebraMap i).comp continuous_fst).mul continuous_snd
  let : T2Space (E.B i) := (E.localData i).fieldT2
  exact isModuleTopologyOfFiniteDimensional

/-- A cyclic coefficient algebra written as a cycle of copies of one of its component fields. -/
structure Cycle (σ : E.L ≃ₐ[F] E.L) (l : ℕ) where
  index : E.I
  lengthPred : ℕ
  fieldDegree : ℕ
  fieldAction : E.B index ≃ₐ[F] E.B index
  coordinates : E.L ≃ₐ[F] (Fin (lengthPred + 1) → E.B index)
  degree_eq : (lengthPred + 1) * fieldDegree = l
  cyclic : IsCyclicAlgebra fieldAction fieldDegree
  shift (x : E.L) (j : Fin lengthPred) : coordinates (σ x) j.castSucc = coordinates x j.succ
  wrap (x : E.L) : coordinates (σ x) (Fin.last lengthPred) = fieldAction (coordinates x 0)

variable {E} {σ : E.L ≃ₐ[F] E.L} {l : ℕ}

/-- Projection to a component field and the successive powers of the generator give cycle
coordinates. -/
def cycle (h : IsCyclicAlgebra σ l) : E.Cycle σ l := by
  classical
  let i : E.I := Classical.choice inferInstance
  let π := Pi.evalAlgHom F (fun j => E.B j) i
  have hπ : Function.Surjective π := by
    intro x
    exact ⟨Pi.single i x, Pi.single_eq_same i x⟩
  let hdata := exists_cyclicCoordinates h hπ
  let m := hdata.choose
  let d := hdata.choose_spec.choose
  let c := hdata.choose_spec.choose_spec.choose
  let τ := hdata.choose_spec.choose_spec.choose_spec.choose
  have hp := hdata.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨i, m, d, τ, c, hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

namespace Cycle

variable (A : E.Cycle σ l)

theorem continuous_coordinates : Continuous A.coordinates := by
  let := E.isModuleTopology
  let := E.componentIsModuleTopology A.index
  exact IsModuleTopology.continuous_of_linearMap A.coordinates.toLinearMap

theorem continuous_coordinates_symm : Continuous A.coordinates.symm := by
  let := E.isModuleTopology
  let := E.componentIsModuleTopology A.index
  exact IsModuleTopology.continuous_of_linearMap A.coordinates.symm.toLinearMap

theorem coordinates_integral_iff (x : E.L) :
    (∀ i, A.coordinates x i ∈ (E.localData A.index).Integers) ↔ x ∈ E.integralCoefficients := by
  simp_rw [← HasCompactPowers.iff_mem_integers (E.localData A.index), ← HasCompactPowers.pi_iff,
    ← E.hasCompactPowers_iff]
  constructor
  · intro hx
    have h := hx.map A.coordinates.symm.toMonoidHom A.continuous_coordinates_symm
    change HasCompactPowers (A.coordinates.symm (A.coordinates x)) at h
    rwa [AlgEquiv.symm_apply_apply] at h
  · intro hx
    exact hx.map A.coordinates.toMonoidHom A.continuous_coordinates

/-- General linear group coordinates associated to the chosen coefficient cycle. -/
abbrev linearCoordinates (r : ℕ) :
    GeneralLinear r E.L ≃ₜ* (Fin (A.lengthPred + 1) → GeneralLinear r (E.B A.index)) :=
  cyclicProductGLCoordinates (n := r) A.coordinates A.continuous_coordinates A.continuous_coordinates_symm

theorem linearCoordinates_integral_iff (r : ℕ) (g : GeneralLinear r E.L) :
    (∀ i, A.linearCoordinates r g i ∈
      GeneralLinearGroup.integralSubgroup (Fin r) (E.localData A.index).Integers) ↔
      g ∈ GeneralLinearGroup.integralSubgroup (Fin r) E.integralCoefficients := by
  simp only [GeneralLinearGroup.mem_integralSubgroup]
  constructor
  · intro h
    refine ⟨fun a b => (A.coordinates_integral_iff (g a b)).mp (fun i => (h i).1 a b), ?_⟩
    intro a b
    apply (A.coordinates_integral_iff (g⁻¹ a b)).mp
    intro i
    have hi := (h i).2 a b
    rw [← Pi.inv_apply, ← map_inv (A.linearCoordinates r)] at hi
    exact hi
  · intro h i
    refine ⟨fun a b => (A.coordinates_integral_iff _).mpr (h.1 a b) i, ?_⟩
    intro a b
    rw [← Pi.inv_apply, ← map_inv (A.linearCoordinates r)]
    exact (A.coordinates_integral_iff _).mpr (h.2 a b) i

attribute [local instance high] generalLinearBorel
attribute [local instance] generalLinear_borelSpace

/-- The volume-one general linear Haar is the product of the volume-one measures in
cycle coordinates. -/
theorem etaleIntegralLinearHaar_eq_cycle (r : ℕ) :
    let T := E.localData A.index
    letI : T2Space (E.B A.index) := T.fieldT2
    etaleIntegralLinearHaar E r = Measure.map (A.linearCoordinates r).symm
      (Measure.pi fun _ : Fin (A.lengthPred + 1) =>
        integralLinearHaar (n := r) (topology := (inferInstance : TopologicalSpace (E.B A.index)))
          T.Integers T.isOpen_integers T.isCompact_integers) := by
  intro T
  let := E.linear_locallyCompactSpace r
  let := E.linear_secondCountableTopology r
  let := LocalFieldTopology.generalLinear_locallyCompactSpace (E.B A.index) r
  let := LocalFieldTopology.generalLinear_secondCountableTopology (E.B A.index) r
  let (i : E.I) : T2Space (E.B i) := (E.localData i).fieldT2
  let : T2Space E.L := inferInstanceAs (T2Space (∀ i, E.B i))
  let K := GeneralLinearGroup.integralOpenSubgroup (Fin r) E.integralCoefficients
    E.isOpen_integralCoefficients
  let μ (_ : Fin (A.lengthPred + 1)) : Measure (GeneralLinear r (E.B A.index)) :=
    integralLinearHaar (n := r) T.Integers T.isOpen_integers T.isCompact_integers
  let (i : Fin (A.lengthPred + 1)) : (μ i).IsHaarMeasure := by dsimp [μ]; infer_instance
  let (i : Fin (A.lengthPred + 1)) : SigmaFinite (μ i) := inferInstance
  let : (Measure.pi μ).IsHaarMeasure := inferInstance
  change etaleIntegralLinearHaar E r = Measure.map (A.linearCoordinates r).symm (Measure.pi μ)
  refine Langlands.Shimura.KottwitzLocal.eq_map_symm_of_measure_eq_one (A.linearCoordinates r)
    _ _ (K : Set (GeneralLinear r E.L)) K.isOpen.measurableSet
    (integralLinearHaar_integralSubgroup E.integralCoefficients E.isOpen_integralCoefficients
      E.isCompact_integralCoefficients) ?_
  let J := GeneralLinearGroup.integralSubgroup (Fin r) T.Integers
  have hpre : (A.linearCoordinates r).symm ⁻¹' (K : Set (GeneralLinear r E.L)) =
      univ.pi (fun _ : Fin (A.lengthPred + 1) => (J : Set (GeneralLinear r (E.B A.index)))) := by
    ext p
    rw [mem_univ_pi]
    change (A.linearCoordinates r).symm p ∈
      GeneralLinearGroup.integralSubgroup (Fin r) E.integralCoefficients ↔ ∀ i, p i ∈ J
    simpa only [ContinuousMulEquiv.apply_symm_apply] using
      (A.linearCoordinates_integral_iff r ((A.linearCoordinates r).symm p)).symm
  rw [hpre, Measure.pi_pi]
  simp [J, μ]

end Cycle

end UnramifiedEtaleCoordinates

end Langlands.BaseChange.Unitary
