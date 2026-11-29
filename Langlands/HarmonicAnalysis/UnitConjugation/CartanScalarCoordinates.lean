import Langlands.BruhatTits.RationalPoints.CentralNormKernel.Laurent
import Langlands.HarmonicAnalysis.UnitConjugation.CenterDecomposition
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerStructure
import Langlands.LocalField.FiniteExtension
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # Scalar coordinates and a compact factor in a regular stabilizer -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open BruhatTits.RationalPoints.CentralNormKernel Function Metric Set

universe u v w

section ScalarUnits

variable (F : Type u) [CommRing F] {A : Type v} [Ring A] [Algebra F A]
  {I : Type w} [Fintype I] {p : I → A}

/-- Scalar units acting in the coordinates of a complete family of orthogonal idempotents. -/
def idempotentScalarUnits (hp : CompleteOrthogonalIdempotents p) : (I → Fˣ) →* Aˣ where
  toFun t :=
    { val := ∑ i, (t i : F) • p i
      inv := ∑ i, (((t i)⁻¹ : Fˣ) : F) • p i
      val_inv := by
        rw [sum_smul_mul_sum_smul hp.toOrthogonalIdempotents]
        simpa only [Units.mul_inv, one_smul] using hp.complete
      inv_val := by
        rw [sum_smul_mul_sum_smul hp.toOrthogonalIdempotents]
        simpa only [Units.inv_mul, one_smul] using hp.complete }
  map_one' := Units.ext (by simpa only [Pi.one_apply, Units.val_one, one_smul] using hp.complete)
  map_mul' t s := Units.ext (sum_smul_mul_sum_smul hp.toOrthogonalIdempotents _ _).symm

@[simp]
theorem idempotentScalarUnits_val (hp : CompleteOrthogonalIdempotents p) (t : I → Fˣ) :
    (idempotentScalarUnits F hp t : A) = ∑ i, (t i : F) • p i := rfl

end ScalarUnits

private theorem exists_compact_fieldUnit_power_representatives
    (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
    (E : Type v) [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
    (π : Fˣ) (hπ : 1 < ‖(π : F)‖) :
    ∃ S : Set Eˣ, IsCompact S ∧ ∀ x : Eˣ, ∃ n : ℤ, ∃ s ∈ S,
      x = s * Units.map (algebraMap F E).toMonoidHom (π ^ n) := by
  have : ProperSpace E := FiniteDimensional.proper F E
  let r : ℝ := 1 / ‖(π : F)‖
  have hr : 0 < r := one_div_pos.mpr (zero_lt_one.trans hπ)
  let T := closedBall (0 : E) 1 ∩ {x : E | r ≤ ‖x‖}
  have hT : IsCompact T :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let S := (Units.val : Eˣ → E) ⁻¹' T
  have hS : IsCompact S := by
    apply Units.isOpenEmbedding_val.isInducing.isCompact_preimage' hT
    intro y hy
    exact ⟨Units.mk0 y (norm_pos_iff.mp (hr.trans_le hy.2)), rfl⟩
  refine ⟨S, hS, fun x => ?_⟩
  obtain ⟨n, _, hlt, hge, _⟩ := rescale_to_shell_zpow hπ zero_lt_one x.ne_zero
  let j := Units.map (algebraMap F E).toMonoidHom
  let s := j (π ^ n) * x
  have hs : s ∈ S := by
    change algebraMap F E (((π ^ n : Fˣ) : F)) * (x : E) ∈ T
    rw [← Algebra.smul_def, Units.val_zpow_eq_zpow_val]
    exact ⟨mem_closedBall_zero_iff.mpr hlt.le, hge⟩
  refine ⟨-n, s, hs, ?_⟩
  change x = j (π ^ n) * x * j (π ^ (-n))
  rw [zpow_neg, map_inv, mul_comm (j (π ^ n)) x, mul_inv_cancel_right]

/-- A regular stabilizer has scalar coordinates given by orthogonal idempotents.
Every stabilizer unit is a product of a unit in one compact set and a scalar
unit whose coordinates are integer powers of one prescribed base-field unit. -/
def CartanScalarCoordinatesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A]
    (x : A), x ∈ regularSet F A →
    letI := LocalGalois.localNormedField F
    ∀ (π : Fˣ), 1 < ‖(π : F)‖ →
    ∃ (I : Type v) (_ : Fintype I) (p : I → A) (hp : CompleteOrthogonalIdempotents p),
      (∀ i, p i ≠ 0) ∧ (∀ i, Commute (p i) x) ∧
      ∃ S : Set Aˣ, IsCompact S ∧ S ⊆ conjugationCentralizer x ∧
        ∀ g ∈ conjugationCentralizer x, ∃ s ∈ S, ∃ n : I → ℤ,
          g = s * idempotentScalarUnits F hp (fun i => π ^ n i)

theorem cartanScalarCoordinates : CartanScalarCoordinatesStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ A _ _ _ _ _ _ x hx
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  intro π hπ
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let C := Subalgebra.centralizer F ({x} : Set A)
  obtain ⟨_, _, hComm, hRed⟩ := regularCentralizerStructure F A x hx
  let : CommRing C := { (inferInstance : Ring C) with mul_comm := hComm }
  let : IsReduced C := hRed
  let : IsArtinianRing C := IsArtinianRing.of_finite F C
  let : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
  let I := MaximalSpectrum C
  let : Fintype I := Fintype.ofFinite I
  let E (i : I) := C ⧸ i.asIdeal
  let _ (i : I) : Field (E i) := Ideal.Quotient.field i.asIdeal
  let _ (i : I) : Module.Finite F (E i) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom F C (E i)).toLinearMap
      Ideal.Quotient.mk_surjective
  let _ (i : I) : NontriviallyNormedField (E i) := LocalField.FiniteExtension.normedField F (E i)
  let _ (i : I) : TopologicalSpace (E i) :=
    (LocalField.FiniteExtension.normedField F (E i)).toUniformSpace.toTopologicalSpace
  let _ (i : I) : NormedAlgebra F (E i) := LocalField.FiniteExtension.normedAlgebra F (E i)
  let _ (i : I) : IsModuleTopology F (E i) := isModuleTopologyOfFiniteDimensional
  let d : C ≃ₐ[F] (∀ i, E i) := (IsArtinianRing.equivPi C).restrictScalars F
  let dTop : C ≃ₜ* (∀ i, E i) :=
    { d.toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap d.toLinearEquiv.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap d.symm.toLinearEquiv.toLinearMap }
  let du := (Units.mapContinuousMulEquiv dTop).trans ContinuousMulEquiv.piUnits
  let f : Cˣ →* Aˣ := Units.map C.val.toMonoidHom
  have hf : Continuous f := Units.continuous_iff.mpr
    ⟨continuous_subtype_val.comp Units.continuous_val,
      continuous_subtype_val.comp Units.continuous_coe_inv⟩
  have hmem (g : Cˣ) : f g ∈ conjugationCentralizer x :=
    (mem_conjugationCentralizer_iff x _).2
      ((IdempotentCentralizer.mem_centralizer_singleton_iff F).1 g.val.property).symm
  let p (i : I) : A := (d.symm (Pi.single i (1 : E i)) : C)
  have hp : CompleteOrthogonalIdempotents p :=
    (CompleteOrthogonalIdempotents.single E).map (C.val.toRingHom.comp d.symm.toRingEquiv.toRingHom)
  have hp0 (i : I) : p i ≠ 0 := by
    intro h
    have h' : d.symm (Pi.single i (1 : E i)) = 0 := Subtype.ext h
    have h'' := congrArg (fun z : C => d z i) h'
    exact one_ne_zero (by
      simpa only [d.apply_symm_apply, Pi.single_eq_same, map_zero, Pi.zero_apply] using h'')
  have hpx (i : I) : Commute (p i) x :=
    ((IdempotentCentralizer.mem_centralizer_singleton_iff F).1
      (d.symm (Pi.single i (1 : E i))).property).symm
  choose S hS hCover using fun i => exists_compact_fieldUnit_power_representatives F (E i) π hπ
  let T : Set Aˣ := f '' (du.symm '' Set.pi univ S)
  have hT : IsCompact T := ((isCompact_univ_pi hS).image du.symm.continuous).image hf
  refine ⟨I, inferInstance, p, hp, hp0, hpx, T, hT, ?_, ?_⟩
  · rintro _ ⟨g, _, rfl⟩
    exact hmem g
  · intro g hg
    let a : C := ⟨g.val, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
      ((mem_conjugationCentralizer_iff x g).1 hg).symm⟩
    let b : C := ⟨((g⁻¹ : Aˣ) : A), (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
      ((mem_conjugationCentralizer_iff x g⁻¹).1 ((conjugationCentralizer x).inv_mem hg)).symm⟩
    let w : Cˣ := ⟨a, b, Subtype.ext g.val_inv, Subtype.ext g.inv_val⟩
    have hw : f w = g := Units.ext rfl
    choose n s hs hEq using fun i => hCover i (du w i)
    let zPi (i : I) := Units.map (algebraMap F (E i)).toMonoidHom (π ^ n i)
    let z := du.symm zPi
    let k := du.symm s
    have hwk : w = k * z := by
      apply du.injective
      rw [map_mul, du.apply_symm_apply, du.apply_symm_apply]
      exact funext hEq
    have hzEval : d z.val = fun i => algebraMap F (E i) (((π ^ n i : Fˣ) : F)) := by
      funext i
      exact congrArg (fun a : ∀ i, (E i)ˣ => (a i : E i)) (du.apply_symm_apply zPi)
    have hzSum : z.val = ∑ i : I, (((π ^ n i : Fˣ) : F)) • d.symm (Pi.single i (1 : E i)) := by
      apply d.injective
      rw [hzEval, map_sum]
      simp only [map_smul, AlgEquiv.apply_symm_apply]
      rw [← Finset.univ_sum_single (fun i : I => algebraMap F (E i) (((π ^ n i : Fˣ) : F)))]
      apply Finset.sum_congr rfl
      intro i _
      funext j
      by_cases hji : j = i
      · subst j
        simp [Algebra.smul_def]
      · simp [Pi.single_eq_of_ne hji]
    have hz : f z = idempotentScalarUnits F hp (fun i => π ^ n i) := by
      apply Units.ext
      change C.val z.val = _
      rw [idempotentScalarUnits_val, hzSum, map_sum]
      simp only [map_smul, p]
      rfl
    refine ⟨f k, ⟨k, ⟨s, fun i _ => hs i, rfl⟩, rfl⟩, n, ?_⟩
    rw [← hw, hwk, map_mul, hz]

end Langlands.HarmonicAnalysis.UnitConjugation
