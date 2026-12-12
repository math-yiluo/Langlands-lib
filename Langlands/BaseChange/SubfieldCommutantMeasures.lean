import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.BaseChange.SubfieldOrbitalReduction

/-! # Centralizer measures in subfield commutant coordinates -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory QuotientIntegration _root_.Topology TraceFormula
open SubfieldCommutantGroup SubfieldOrbitalReduction

universe u v

section Equivalence

variable {F : Type u} [Field F] [TopologicalSpace F]
  {D : Type v} [Field D] [TopologicalSpace D] [Algebra F D]
  {n t : ℕ} [Module D (Fin n → F)] [IsScalarTower F D (Fin n → F)]
  (θ : subfieldCommutant F D n ≃ₜ* GeneralLinear t D)
  (δ : Dˣ) (z : GeneralLinear t D)

local notation "C" => subfieldCommutant F D n
local notation "G" => GeneralLinear n F
local notation "H" => GeneralLinear t D
local notation "γ" => (((subfieldScalar δ * θ.symm z : C) : G))

/-- In the commutant coordinates, the centralizer of the lower element
is the centralizer of its regular scalar multiple in the upper group. -/
def subfieldCommutantCentralizerEquiv (hγ : IsRegularSemisimple γ) :
    glCentralizer z ≃ₜ* glCentralizer γ := by
  let j : H →* G := (subfieldCommutant F D n).subtype.comp θ.symm.toMulEquiv.toMonoidHom
  have hmem (x : H) : j x ∈ glCentralizer γ ↔ x ∈ glCentralizer z := by
    rw [glCentralizer_eq_centralizer, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    change ((θ.symm x : C) : G) * γ = γ * ((θ.symm x : C) : G) ↔ x * z = z * x
    rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, Subtype.coe_inj]
    have hleft : θ.symm x * (subfieldScalar δ * θ.symm z) =
        subfieldScalar δ * (θ.symm x * θ.symm z) := by
      rw [← mul_assoc, ← (subfieldScalar_commute δ (θ.symm x)).eq, mul_assoc]
    rw [hleft, mul_assoc, mul_left_cancel_iff, ← map_mul, ← map_mul,
      θ.symm.injective.eq_iff]
  let jT : glCentralizer z →* glCentralizer γ :=
    (j.comp (glCentralizer z).subtype).codRestrict _ fun x => (hmem x.val).mpr x.property
  have hC : IsEmbedding (Subtype.val : C → G) := IsEmbedding.subtypeVal
  have hj : IsEmbedding (fun x : glCentralizer z => (jT x).val) :=
    hC.comp (θ.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
  let e := MulEquiv.ofBijective jT
    ⟨fun _ _ h => hj.injective (congrArg Subtype.val h), by
      intro y
      have hy : y.val ∈ C := mem_subfieldCommutant_of_mem_twistedCentralizer
        (subfieldScalar δ * θ.symm z : C).property hγ y.property
      let x : H := θ ⟨y.val, hy⟩
      have hx : j x = y.val := congrArg Subtype.val (θ.symm_apply_apply ⟨y.val, hy⟩)
      refine ⟨⟨x, (hmem x).mp (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩⟩
  refine { e with
    continuous_toFun := hj.continuous.subtype_mk _
    continuous_invFun := hj.continuous_iff.mpr ?_ }
  change Continuous (fun x => (e (e.symm x)).val)
  simpa only [MulEquiv.apply_symm_apply] using
    (continuous_subtype_val : Continuous (Subtype.val : glCentralizer γ → G))

@[simp] theorem subfieldCommutantCentralizerEquiv_apply_coe (hγ : IsRegularSemisimple γ)
    (x : glCentralizer z) :
    (subfieldCommutantCentralizerEquiv θ δ z hγ x).val = (θ.symm x.val : C).val :=
  rfl

end Equivalence

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- A Haar measure on the upper centralizer determines a lower centralizer
Haar measure and a compatible lower quotient measure. -/
def SubfieldCommutantMeasuresStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (D : Type v) [Field D] [TopologicalSpace D] [IsTopologicalRing D] [Algebra F D]
    (n t : ℕ) [Module D (Fin n → F)] [IsScalarTower F D (Fin n → F)],
    let C := subfieldCommutant F D n
    let G := GeneralLinear n F
    let H := GeneralLinear t D
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
      [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
      (θ : C ≃ₜ* H) (δ : Dˣ) (z : H) (γ : G),
      γ = ((subfieldScalar (F := F) (n := n) δ * θ.symm z : C) : G) →
      IsRegularSemisimple γ →
      ∀ (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
        (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant],
      ∃ (μT' : Measure (glCentralizer z)) (_ : μT'.IsHaarMeasure)
        (_ : μT'.IsMulRightInvariant) (ν' : Measure (LeftQuotient (glCentralizer z))),
        IsCompatible (glCentralizer z) μ μT' ν' ∧
        μT.map Subtype.val = μT'.map (fun x : glCentralizer z => ((θ.symm x.val : C) : G))

theorem subfieldCommutantMeasures : SubfieldCommutantMeasuresStatement.{u,v} := by
  intro F _ _ _ D _ _ _ _ n t _ _ C G H _ _ _ _ _ _ _ θ δ z γ hγ hreg μ _ _ μT _ _
  subst γ
  let e := subfieldCommutantCentralizerEquiv θ δ z hreg
  let μT' := μT.map e.symm
  have hclosed : IsClosed (glCentralizer z : Set H) := by
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer {z}
  let : LocallyCompactSpace (glCentralizer z) := hclosed.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer z) := IsEmbedding.subtypeVal.secondCountableTopology
  let : μT'.IsHaarMeasure := e.symm.isHaarMeasure_map μT
  let : μT'.IsMulRightInvariant := isMulRightInvariant_map e.symm μT
  let : μT'.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μT'
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  obtain ⟨ν', hν'⟩ := compatibleMeasureExists _ hclosed μ μT'
  refine ⟨μT', inferInstance, inferInstance, ν', hν', ?_⟩
  have hj : Measurable (fun x : glCentralizer z => ((θ.symm x.val : C) : G)) :=
    (continuous_subtype_val.comp (θ.symm.continuous.comp continuous_subtype_val)).measurable
  have he : Measurable (⇑e.symm) := e.symm.continuous.measurable
  rw [show μT' = μT.map e.symm from rfl, Measure.map_map hj he]
  congr 1
  funext x
  exact (congrArg Subtype.val (e.apply_symm_apply x)).symm

#check SubfieldCommutantMeasuresStatement.{u,v}

end Langlands.BaseChange
