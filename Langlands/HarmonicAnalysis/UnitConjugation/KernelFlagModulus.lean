import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.HaarConjugacy
import Langlands.HarmonicAnalysis.UnitConjugation.KernelFlagOrbit
import Langlands.HarmonicAnalysis.UnitConjugation.UnitGroupUnimodularity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The modular character on the strict kernel-flag slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure Module
open scoped ENNReal NNReal

universe u v

private theorem modularCharacter_eq_innerHaarChar
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (g : G) : modularCharacter g = mulEquivHaarChar (Langlands.Haar.conjugationContinuousMulEquiv g) := by
  let μ : Measure G := haar
  let c := modularCharacter (g⁻¹)
  have hc : c ≠ 0 := (modularCharacterFun_pos g⁻¹).ne'
  have hm : μ.map (Langlands.Haar.conjugationContinuousMulEquiv g) = c • μ := by
    change μ.map ((fun x => x * g⁻¹) ∘ (fun x => g * x)) = _
    rw [← Measure.map_map (measurable_mul_const _) (measurable_const_mul _), map_mul_left_eq_self]
    exact map_right_mul_eq_modularCharacterFun_smul μ _
  have he := mulEquivHaarChar_smul_map μ (Langlands.Haar.conjugationContinuousMulEquiv g)
  rw [hm, smul_smul] at he
  have hChar : c * mulEquivHaarChar (Langlands.Haar.conjugationContinuousMulEquiv g) = 1 := by
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (1 : G)
    have hμK : μ.real K ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨(measure_pos_of_mem_nhds μ hKn).ne',
        hKc.measure_lt_top.ne⟩
    have hs := congrArg (fun m : Measure G => m.real K) he
    simp only [measureReal_def, Measure.smul_apply] at hs
    change ((↑(mulEquivHaarChar (Langlands.Haar.conjugationContinuousMulEquiv g) * c) : ℝ≥0∞)
      * μ K).toReal = (μ K).toReal at hs
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hs
    apply NNReal.coe_injective
    rw [mul_comm c, NNReal.coe_one]
    exact mul_right_cancel₀ hμK (hs.trans (one_mul _).symm)
  apply mul_left_cancel₀ hc
  rw [hChar]
  change modularCharacter (g⁻¹) * modularCharacter g = 1
  rw [← map_mul, inv_mul_cancel, map_one]

section Determinant

variable {F : Type u} [Field F] [CharZero F] {A : Type v} [Ring A] [Algebra F A]
  [FiniteDimensional F A] [IsSemisimpleRing A] [TopologicalSpace A] [IsTopologicalRing A]

private def kernelFlagStrictLinearEquiv (x : A) (g : kernelFlagUnitGroup F x) :
    kernelFlagStrict F x ≃ₗ[F] kernelFlagStrict F x where
  toEquiv := (kernelFlagStrictHomeomorph F x g).toEquiv
  map_add' a b := Subtype.ext (map_add (conjugationLinearEquiv F g.val) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (conjugationLinearEquiv F g.val) r a.val)

private theorem det_kernelFlagStrict_mul_eq {x : A} {m : ℕ} {e : ℕ → A}
    (h : IsKernelFlagSplitting x m e) (u : (kernelFlagAlgebra F x)ˣ) :
    let g : kernelFlagUnitGroup F x :=
      ⟨Units.map (kernelFlagAlgebra F x).val.toMonoidHom u, ⟨u, rfl⟩⟩
    LinearEquiv.det (kernelFlagStrictLinearEquiv x g) =
      LinearEquiv.det (conjugationLinearEquiv F g.val) *
        LinearEquiv.det (conjugationLinearEquiv F u) := by
  intro g
  let B := kernelFlagAlgebra F x
  let V := kernelFlagStrict F x
  let eA := conjugationLinearEquiv F g.val
  let eB := conjugationLinearEquiv F u
  let eV := kernelFlagStrictLinearEquiv x g
  have hEV (v : V) : (eV v : A) = eA v.val := rfl
  have hEB (b : B) : (eB b : A) = eA b.val := rfl
  have hStable : V.map eA.toLinearMap = V := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (eV ⟨w, hw⟩).property
    · intro hv
      refine ⟨(eV.symm ⟨v, hv⟩).val, (eV.symm ⟨v, hv⟩).property, ?_⟩
      change eA (eV.symm ⟨v, hv⟩).val = v
      rw [← hEV, eV.apply_symm_apply]
  let eQ := Submodule.Quotient.equiv V V eA hStable
  let T := traceFormPairing F A
  let L : A →ₗ[F] Module.Dual F B := B.toSubmodule.dualRestrict.comp
    (T.toDual traceFormPairing_nondegenerate).toLinearMap
  have hL (a : A) (b : B) : L a b = T a b.val := rfl
  have hKer : V = L.ker := by
    rw [show V = T.orthogonal B.toSubmodule from kernelFlagStrict_eq_traceOrthogonal F h]
    ext a
    rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker]
    constructor
    · intro ha
      ext b
      rw [hL, LinearMap.zero_apply, traceFormPairing_comm]
      exact ha b.val b.property
    · intro ha b hb
      rw [traceFormPairing_comm, ← hL a (⟨b, hb⟩ : B), ha, LinearMap.zero_apply]
  have hLsurj : Surjective L :=
    (Subspace.dualRestrict_surjective (W := B.toSubmodule)).comp
      (T.toDual traceFormPairing_nondegenerate).surjective
  let J : (A ⧸ V) ≃ₗ[F] Module.Dual F B := LinearEquiv.ofBijective (V.liftQ L hKer.le)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' V L hKer),
      fun a => by obtain ⟨b, rfl⟩ := hLsurj a; exact ⟨Submodule.Quotient.mk b, rfl⟩⟩
  have hConj : J.conj eQ.toLinearMap = eB.symm.toLinearMap.dualMap := by
    apply LinearMap.ext
    intro l
    obtain ⟨q, rfl⟩ := J.surjective l
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      rw [LinearEquiv.conj_apply_apply, J.symm_apply_apply]
      ext b
      change T (eA a) b.val = T a (eB.symm b).val
      calc
        _ = T (eA a) (eA (eB.symm b).val) := by rw [← hEB, eB.apply_symm_apply]
        _ = _ := traceFormPairing_conj g.val a (eB.symm b).val
  have hDetQ : LinearEquiv.det eQ = (LinearEquiv.det eB)⁻¹ := by
    apply Units.ext
    have hD := congrArg LinearMap.det hConj
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_dualMap,
      ← LinearEquiv.coe_det, ← LinearEquiv.coe_det, LinearEquiv.det_symm, map_inv] at hD
    exact hD
  have hDet : LinearEquiv.det eA = LinearEquiv.det eV * LinearEquiv.det eQ := by
    apply Units.ext
    have hKeep : V ≤ V.comap eA.toLinearMap := fun v hv => (eV ⟨v, hv⟩).property
    have hVeq : eV.toLinearMap = eA.toLinearMap.restrict (p := V) (q := V) hKeep := by
      ext v
      rfl
    have hQeq : eQ.toLinearMap = V.mapQ V eA.toLinearMap hKeep := by
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ a => rfl
    simp only [Units.val_mul, LinearEquiv.coe_det, hVeq, hQeq]
    exact LinearMap.det_eq_det_mul_det V eA.toLinearMap hKeep
  change LinearEquiv.det eV = LinearEquiv.det eA * LinearEquiv.det eB
  rw [hDet, hDetQ, mul_assoc, inv_mul_cancel, mul_one]

end Determinant

section Haar

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  {x : A} {m : ℕ} {e : ℕ → A}
  [LocallyCompactSpace (kernelFlagUnitGroup F x)]
  [MeasurableSpace (kernelFlagStrict F x)] [BorelSpace (kernelFlagStrict F x)]

include F in
/-- Inverse conjugation scales additive Haar on the strictly lowering subspace
by the modular character of the kernel flag unit group. -/
theorem map_kernelFlagStrictHaar (h : IsKernelFlagSplitting x m e)
    (g : kernelFlagUnitGroup F x) (μ : Measure (kernelFlagStrict F x)) [μ.IsAddHaarMeasure] :
    μ.map (kernelFlagStrictHomeomorph F x g⁻¹) = (modularCharacter g : ℝ≥0∞) • μ := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  let B := kernelFlagAlgebra F x
  let V := kernelFlagStrict F x
  let P := kernelFlagUnitGroup F x
  let : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology ↥(P : Set Aˣ))
  let : IsModuleTopology F B := isModuleTopology_submodule B.toSubmodule
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : IsModuleTopology F V := isModuleTopology_submodule V
  let : MeasurableSpace B := borel _
  let : BorelSpace B := ⟨rfl⟩
  let : MeasurableSpace Bˣ := borel _
  let : BorelSpace Bˣ := ⟨rfl⟩
  let j := kernelFlagUnitsEquiv F x
  let : LocallyCompactSpace Bˣ := j.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  obtain ⟨u, rfl⟩ := j.surjective g
  let eV := kernelFlagStrictLinearEquiv x (j u)
  let eB := conjugationLinearEquiv F u
  let eA := conjugationLinearEquiv F (j u).val
  let α := Langlands.Haar.conjugationContinuousMulEquiv u
  let β := Langlands.Haar.conjugationContinuousMulEquiv (j u)
  have hComp (v : Bˣ) : j (α v) = β (j v) := by
    change j (u * v * u⁻¹) = j u * j v * (j u)⁻¹
    rw [map_mul, map_mul, map_inv]
  have hδ : modularCharacter (j u) = distribHaarChar F (LinearEquiv.det eB) := by
    rw [modularCharacter_eq_innerHaarChar, ← Geometric.haarChar_eq_of_conjugacy j α β hComp]
    exact mulEquivHaarChar_units_eq_det α eB (fun _ => rfl)
  have hA : distribHaarChar F (LinearEquiv.det eA) = 1 := by
    have hDet := det_conjugationLinearEquiv_mul_self
      (isInvariantPairing_traceFormPairing (F := F) (A := A)) (j u).val
    apply (sq_eq_sq₀ zero_le zero_le).mp
    simpa only [eA, map_mul, map_one, pow_two, one_mul] using congrArg (distribHaarChar F) hDet
  have hV : distribHaarChar F (LinearEquiv.det eV) = distribHaarChar F (LinearEquiv.det eB) := by
    rw [show LinearEquiv.det eV = LinearEquiv.det eA * LinearEquiv.det eB from
      det_kernelFlagStrict_mul_eq h u, map_mul, hA, one_mul]
  change μ.map eV.symm = (modularCharacter (j u) : ℝ≥0∞) • μ
  simp only [map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv, inv_inv, hV, hδ]
  rfl

/-- The Haar measure on the open flag orbit has the same covariance. -/
theorem map_kernelFlagOrbitHaar (h : IsKernelFlagSplitting x m e)
    (hO : IsOpen (kernelFlagOrbit F x)) (g : kernelFlagUnitGroup F x)
    (μ : Measure (kernelFlagStrict F x)) [μ.IsAddHaarMeasure] :
    (μ.restrict (kernelFlagOrbit F x)).map (kernelFlagStrictHomeomorph F x g⁻¹) =
      (modularCharacter g : ℝ≥0∞) • μ.restrict (kernelFlagOrbit F x) := by
  have hPre : (kernelFlagStrictHomeomorph F x g⁻¹) ⁻¹' kernelFlagOrbit F x = kernelFlagOrbit F x :=
    Set.ext (kernelFlagOrbit_invariant F x g⁻¹)
  calc
    _ = (μ.map (kernelFlagStrictHomeomorph F x g⁻¹)).restrict (kernelFlagOrbit F x) := by
      rw [Measure.restrict_map (kernelFlagStrictHomeomorph F x g⁻¹).continuous.measurable hO.measurableSet, hPre]
    _ = _ := by rw [map_kernelFlagStrictHaar F h g, Measure.restrict_smul]

end Haar

/-- Haar on the open kernel-flag orbit scales under inverse conjugation by the
modular character of the flag unit group. -/
def KernelFlagModulusStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (x : A) (m : ℕ) (e : ℕ → A) [LocallyCompactSpace (kernelFlagUnitGroup F x)]
    [MeasurableSpace (kernelFlagStrict F x)] [BorelSpace (kernelFlagStrict F x)],
    IsKernelFlagSplitting x m e → IsOpen (kernelFlagOrbit F x) →
    ∀ (g : kernelFlagUnitGroup F x) (μ : Measure (kernelFlagStrict F x)) [μ.IsAddHaarMeasure],
      (μ.restrict (kernelFlagOrbit F x)).map (kernelFlagStrictHomeomorph F x g⁻¹) =
        (modularCharacter g : ℝ≥0∞) • μ.restrict (kernelFlagOrbit F x)

theorem kernelFlagModulus : KernelFlagModulusStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ x m e _ _ _ h hO g μ _
  exact map_kernelFlagOrbitHaar F h hO g μ

end Langlands.HarmonicAnalysis.UnitConjugation
