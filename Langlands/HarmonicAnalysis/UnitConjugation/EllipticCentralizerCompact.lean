import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerStructure
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticElement
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.CenterDecomposition
import Langlands.LocalField.FiniteExtension
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # Compactness of an elliptic stabilizer modulo the center -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Metric QuotientIntegration Set _root_.Topology

universe u v

private theorem exists_compact_fieldUnits_mod_scalars
    (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
    (K : Type v) [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] :
    ∃ S : Set Kˣ, IsCompact S ∧ ∀ x : Kˣ, ∃ c : Fˣ, ∃ y ∈ S,
      x = Units.map (algebraMap F K).toMonoidHom c * y := by
  obtain ⟨b, hb⟩ := NormedField.exists_one_lt_norm F
  have : ProperSpace K := FiniteDimensional.proper F K
  let T : Set K := {y | 1 / ‖b‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 1}
  have hT : IsCompact T := by
    have hset : T = closedBall (0 : K) 1 ∩ {y : K | 1 / ‖b‖ ≤ ‖y‖} := by
      ext y
      simp [T, mem_closedBall, dist_zero_right, and_comm]
    rw [hset]
    exact (isCompact_closedBall (0 : K) 1).inter_right (isClosed_le continuous_const
      (continuous_norm : Continuous fun y : K => ‖y‖) (f := fun _ => 1 / ‖b‖))
  let S := (Units.val : Kˣ → K) ⁻¹' T
  have hS : IsCompact S := by
    apply Units.isOpenEmbedding_val.isInducing.isCompact_preimage' hT
    intro y hy
    have hy0 : y ≠ 0 := norm_pos_iff.mp ((one_div_pos.mpr (zero_lt_one.trans hb)).trans_le hy.1)
    exact ⟨Units.mk0 y hy0, rfl⟩
  refine ⟨S, hS, fun x => ?_⟩
  obtain ⟨c, hc, hle, hge, _⟩ := rescale_to_shell hb zero_lt_one x.ne_zero
  let a : Fˣ := Units.mk0 c hc
  let m := Units.map (algebraMap F K).toMonoidHom
  let y := m a * x
  have hy : y ∈ S := by
    change (1 / ‖b‖ ≤ ‖algebraMap F K c * (x : K)‖) ∧ ‖algebraMap F K c * (x : K)‖ ≤ 1
    rw [← Algebra.smul_def]
    exact ⟨hge, hle.le⟩
  refine ⟨a⁻¹, y, hy, ?_⟩
  change x = m (a⁻¹) * (m a * x)
  rw [map_inv, inv_mul_cancel_left]

/-- The stabilizer of a regular elliptic element is compact modulo the center
of the ambient unit group. -/
def EllipticCentralizerCompactStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A]
    (x : A), x ∈ regularSet F A → IsEllipticElement x →
    let H := conjugationCentralizer x
    IsCompact (univ : Set (LeftQuotient ((Subgroup.center Aˣ).subgroupOf H)))

theorem ellipticCentralizerCompact : EllipticCentralizerCompactStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ A _ _ _ _ _ _ x hx hEll
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : T2Space A := t2Space_of_finiteDimensional F A
  let C := Subalgebra.centralizer F ({x} : Set A)
  obtain ⟨_, _, hComm, hRed⟩ := regularCentralizerStructure F A x hx
  let : CommRing C := { (inferInstance : Ring C) with mul_comm := hComm }
  let : IsReduced C := hRed
  let : IsModuleTopology F C := isModuleTopology_submodule C.toSubmodule
  let : IsTopologicalRing C := IsModuleTopology.isTopologicalRing F C
  let : IsArtinianRing C := IsArtinianRing.of_finite F C
  let K (I : MaximalSpectrum C) := C ⧸ I.asIdeal
  let _ (I : MaximalSpectrum C) : Field (K I) := Ideal.Quotient.field I.asIdeal
  let _ (I : MaximalSpectrum C) : Module.Finite F (K I) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom F C (K I)).toLinearMap
      Ideal.Quotient.mk_surjective
  let _ (I : MaximalSpectrum C) : NontriviallyNormedField (K I) :=
    LocalField.FiniteExtension.normedField F (K I)
  let _ (I : MaximalSpectrum C) : TopologicalSpace (K I) :=
    (LocalField.FiniteExtension.normedField F (K I)).toUniformSpace.toTopologicalSpace
  let _ (I : MaximalSpectrum C) : NormedAlgebra F (K I) :=
    LocalField.FiniteExtension.normedAlgebra F (K I)
  let _ (I : MaximalSpectrum C) : IsModuleTopology F (K I) := isModuleTopologyOfFiniteDimensional
  let e : C ≃ₐ[F] (∀ I, K I) := (IsArtinianRing.equivPi C).restrictScalars F
  let eTop : C ≃ₜ* (∀ I, K I) :=
    { e.toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearEquiv.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearEquiv.toLinearMap }
  let eu := (Units.mapContinuousMulEquiv eTop).trans ContinuousMulEquiv.piUnits
  let H := conjugationCentralizer x
  let f : Cˣ →* Aˣ := Units.map C.val.toMonoidHom
  have hf : Continuous f := by
    have hC : IsClosed (C : Set A) := by
      have hset : (C : Set A) = {y | x * y = y * x} :=
        Set.ext fun _ => IdempotentCentralizer.mem_centralizer_singleton_iff F
      rw [hset]
      exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    exact (hC.isClosedEmbedding_subtypeVal.units_map (f := C.val.toMonoidHom)).continuous
  have hmem (y : Cˣ) : f y ∈ H :=
    (mem_conjugationCentralizer_iff x _).2
      ((IdempotentCentralizer.mem_centralizer_singleton_iff F).1 y.val.property).symm
  let g := f.codRestrict H hmem
  have hg : Continuous g := hf.subtype_mk hmem
  have hsurj : Function.Surjective g := by
    intro h
    let a : C := ⟨h.val.val, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
      ((mem_conjugationCentralizer_iff x h.val).1 h.property).symm⟩
    let b : C := ⟨((h.val⁻¹ : Aˣ) : A), (IdempotentCentralizer.mem_centralizer_singleton_iff F).2
      ((mem_conjugationCentralizer_iff x h.val⁻¹).1 (H.inv_mem h.property)).symm⟩
    exact ⟨⟨a, b, Subtype.ext h.val.val_inv, Subtype.ext h.val.inv_val⟩,
      Subtype.ext (Units.ext rfl)⟩
  have : Finite (MaximalSpectrum C) := inferInstance
  let : Fintype (MaximalSpectrum C) := Fintype.ofFinite _
  let p (i : MaximalSpectrum C) : C := e.symm (Pi.single i (1 : K i))
  have hp (i : MaximalSpectrum C) : (p i : A) ∈ Subalgebra.center F A := by
    have hI : IsIdempotentElem (Pi.single i (1 : K i)) := by
      change (Pi.single i (1 : K i) : ∀ j, K j) * Pi.single i 1 = Pi.single i 1
      funext j
      change (Pi.single i (1 : K i) : ∀ j, K j) j * Pi.single i 1 j = Pi.single i 1 j
      by_cases hji : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hji]
    have hI' : IsIdempotentElem (p i : A) := (hI.map e.symm).map C.val
    exact Subalgebra.mem_center_iff.mpr fun a => (hEll _ hI'
      ((IdempotentCentralizer.mem_centralizer_singleton_iff F).1 (p i).property).symm a).symm
  choose S hS hCover using fun i => exists_compact_fieldUnits_mod_scalars F (K i)
  let T := g '' (eu.symm '' Set.pi univ S)
  have hT : IsCompact T := ((isCompact_univ_pi hS).image eu.symm.continuous).image hg
  let Z := (Subgroup.center Aˣ).subgroupOf H
  have hImage : leftQuotientMap Z '' T = univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h h =>
      obtain ⟨xU, rfl⟩ := hsurj h
      choose c y hy hyEq using fun i => hCover i (eu xU i)
      let zPi (i : MaximalSpectrum C) := Units.map (algebraMap F (K i)).toMonoidHom (c i)
      let z := eu.symm zPi
      let k := eu.symm y
      have hxU : xU = z * k := by
        apply eu.injective
        rw [map_mul, eu.apply_symm_apply, eu.apply_symm_apply]
        exact funext hyEq
      have hez : e z.val = fun i => algebraMap F (K i) (c i : F) := by
        funext i
        exact congrArg (fun a : ∀ i, (K i)ˣ => (a i : K i)) (eu.apply_symm_apply zPi)
      have hz : z.val = ∑ i : MaximalSpectrum C, (c i : F) • p i := by
        apply e.injective
        rw [hez, map_sum]
        simp only [map_smul, p, AlgEquiv.apply_symm_apply]
        convert (Finset.univ_sum_single (fun i : MaximalSpectrum C => algebraMap F (K i) (c i : F))).symm using 1
        apply Finset.sum_congr rfl
        intro i _
        funext j
        by_cases hji : j = i
        · subst j; simp [Algebra.smul_def]
        · simp [Pi.single_eq_of_ne hji]
      have hzC : (z.val : A) ∈ Subalgebra.center F A := by
        change C.val z.val ∈ Subalgebra.center F A
        rw [hz, map_sum]
        simp_rw [map_smul]
        exact (Subalgebra.center F A).toSubmodule.sum_mem fun i _ =>
          (Subalgebra.center F A).toSubmodule.smul_mem (c i : F) (hp i)
      have hzZ : g z ∈ Z := by
        apply Subgroup.mem_center_iff.2
        intro u
        apply Units.ext
        exact Subalgebra.mem_center_iff.mp hzC (u : A)
      refine ⟨g k, ⟨k, ⟨y, fun i _ => hy i, rfl⟩, rfl⟩, ?_⟩
      change leftQuotientMap Z (g k) = leftQuotientMap Z (g xU)
      rw [hxU, map_mul]
      exact (leftQuotientMap_subgroup_mul Z ⟨g z, hzZ⟩ (g k)).symm
  change IsCompact (univ : Set (LeftQuotient Z))
  rw [← hImage]
  exact hT.image (leftQuotient_isOpenQuotientMap Z).continuous

end Langlands.HarmonicAnalysis.UnitConjugation
