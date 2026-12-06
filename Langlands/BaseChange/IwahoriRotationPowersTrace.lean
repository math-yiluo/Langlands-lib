import Langlands.BaseChange.SteinbergIwahoriRotationTrace
import Langlands.Representation.Hecke.ActionProjection
import Langlands.Representation.Jacquet.FixedVectorsGenerationProof
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Rotation traces from parahoric fixed spaces -/

noncomputable section

open Matrix MeasureTheory ValuativeRel Langlands.GeneralLinear Langlands.Hecke
open Langlands.HarmonicAnalysis Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u v

private def fixedNormalizerAction
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) :
    Subgroup.normalizer (K : Set G) →* Module.End ℂ (fixedVectors ρ K) where
  toFun g := (ρ g.val).restrict
    (fun _ hx => Jacquet.apply_mem_fixedVectors_of_mem_normalizer ρ K g.property hx)
  map_one' := by
    ext x
    change ρ 1 (x : V) = x
    rw [map_one, Module.End.one_apply]
  map_mul' g h := by
    ext x
    change ρ (g.val * h.val) (x : V) = ρ g.val (ρ h.val (x : V))
    rw [map_mul, Module.End.mul_apply]

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

private abbrev G := GeneralLinear (m + 1) F

variable [MeasurableSpace (G (F := F) (m := m))] [BorelSpace (G (F := F) (m := m))]
  [T2Space (G (F := F) (m := m))] [LocallyCompactSpace (G (F := F) (m := m))]
  [TotallyDisconnectedSpace (G (F := F) (m := m))]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (G (F := F) (m := m)) V) (hρ : IsAdmissible ρ)
  (μ : Measure (G (F := F) (m := m))) [μ.IsHaarMeasure]

omit [T2Space (G (F := F) (m := m))] [LocallyCompactSpace (G (F := F) (m := m))]
  [TotallyDisconnectedSpace (G (F := F) (m := m))] in
private theorem integratedAction_normalizedRotationTest (B : BlockShape (m + 1))
    (k : ℤ) (x : V) :
    integratedAction μ ρ hρ.1 (normalizedRotationTest hπ B μ k) x =
      ρ (iwahoriRotation hπ m ^ k)
        (heckeAction μ ρ hρ.1 (HeckeAlgebra.normalizedIndicator μ
          (rotationParahoric hπ B) (isCompact_rotationParahoric hπ B)) x) :=
  integratedAction_leftTranslate μ ρ hρ.1 _ _ x

private theorem distribution_normalizedRotationTest_of_normalizer (B : BlockShape (m + 1))
    (k : ℤ) (hk : iwahoriRotation hπ m ^ k ∈ Subgroup.normalizer (rotationParahoric hπ B).toSubgroup) :
    Character.distribution μ ρ hρ (normalizedRotationTest hπ B μ k) =
      LinearMap.trace ℂ (fixedVectors ρ (rotationParahoric hπ B).toSubgroup)
        (fixedNormalizerAction ρ (rotationParahoric hπ B).toSubgroup ⟨_, hk⟩) := by
  let K := rotationParahoric hπ B
  let := hρ.2 K
  have hrange : (integratedAction μ ρ hρ.1 (normalizedRotationTest hπ B μ k)).range ≤
      fixedVectors ρ K.toSubgroup := by
    rintro _ ⟨x, rfl⟩
    rw [integratedAction_normalizedRotationTest hπ ρ hρ μ B k]
    exact Jacquet.apply_mem_fixedVectors_of_mem_normalizer ρ K.toSubgroup hk
      (heckeAction_normalizedIndicator_mem μ ρ hρ.1 K (isCompact_rotationParahoric hπ B) x)
  rw [Character.distribution_eq_subspace μ ρ hρ _ (fixedVectors ρ K.toSubgroup) hrange]
  apply congrArg (LinearMap.trace ℂ _)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change integratedAction μ ρ hρ.1 (normalizedRotationTest hπ B μ k) (x : V) =
    ρ (iwahoriRotation hπ m ^ k) (x : V)
  rw [integratedAction_normalizedRotationTest hπ ρ hρ μ B k,
    heckeAction_normalizedIndicator_of_fixed μ ρ hρ.1 K _ x.property]

private theorem distribution_normalizedRotationTest_of_no_fixed (B : BlockShape (m + 1))
    (k : ℤ) (hfin : Module.finrank ℂ (fixedVectors ρ (rotationParahoric hπ B).toSubgroup) = 0) :
    Character.distribution μ ρ hρ (normalizedRotationTest hπ B μ k) = 0 := by
  let K := rotationParahoric hπ B
  let := hρ.2 K
  have hzero : Character.finiteRankIntegratedAction μ ρ hρ (normalizedRotationTest hπ B μ k) = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change integratedAction μ ρ hρ.1 (normalizedRotationTest hπ B μ k) x = 0
    rw [integratedAction_normalizedRotationTest hπ ρ hρ μ B k]
    let y := fixedProjection μ ρ hρ.1 K (isCompact_rotationParahoric hπ B) x
    have hy : y = 0 := (finrank_zero_iff_forall_zero.mp hfin) y
    change ρ (iwahoriRotation hπ m ^ k) (y : V) = 0
    rw [hy, ZeroMemClass.coe_zero, map_zero]
  rw [Character.distribution_apply, hzero, map_zero]

private theorem distribution_normalizedRotationTest_singletons_zpow
    (hfin : Module.finrank ℂ (fixedVectors ρ
      (rotationParahoric hπ (BlockShape.singletons (m + 1))).toSubgroup) = 1) (k : ℤ) :
    Character.distribution μ ρ hρ (normalizedRotationTest hπ (BlockShape.singletons (m + 1)) μ k) =
      Character.distribution μ ρ hρ
        (normalizedRotationTest hπ (BlockShape.singletons (m + 1)) μ 1) ^ k := by
  let B := BlockShape.singletons (m + 1)
  let K := rotationParahoric hπ B
  let S := fixedVectors ρ K.toSubgroup
  let := hρ.2 K
  let N := Subgroup.normalizer (K.toSubgroup : Set (GeneralLinear (m + 1) F))
  have hrot : iwahoriRotation hπ m ∈ N := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro g
    symm
    change iwahoriRotation hπ m * g * (iwahoriRotation hπ m)⁻¹ ∈ J0 F (blkOf B) ↔
      g ∈ J0 F (blkOf B)
    simpa only [pow_one] using
      iwahoriRotation_pow_conj_mem_iwahori_iff hπ (show 1 ≤ m + 1 from Nat.succ_pos m) g
  let ζ : N := ⟨iwahoriRotation hπ m, hrot⟩
  let e : ℂ ≃ₐ[ℂ] Module.End ℂ S :=
    (Module.nonempty_algEquiv_iff_finrank_eq_one.mpr (by rw [Module.finrank_linearMap, hfin, one_mul])).some
  let χ : N →* ℂ := e.symm.toMonoidHom.comp (fixedNormalizerAction ρ K.toSubgroup)
  have htrace (j : ℤ) :
      Character.distribution μ ρ hρ (normalizedRotationTest hπ B μ j) = χ (ζ ^ j) := by
    have hj : iwahoriRotation hπ m ^ j ∈ N := zpow_mem hrot j
    rw [distribution_normalizedRotationTest_of_normalizer hπ ρ hρ μ B j hj]
    have hscalar : fixedNormalizerAction ρ K.toSubgroup (ζ ^ j) =
        algebraMap ℂ (Module.End ℂ S) (χ (ζ ^ j)) := by
      rw [← e.commutes]
      exact (e.apply_symm_apply _).symm
    change LinearMap.trace ℂ S (fixedNormalizerAction ρ K.toSubgroup (ζ ^ j)) = _
    rw [hscalar, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, hfin]
    simp
  change Character.distribution μ ρ hρ (normalizedRotationTest hπ B μ k) =
    Character.distribution μ ρ hρ (normalizedRotationTest hπ B μ 1) ^ k
  rw [htrace k, htrace 1, zpow_one]
  have h := congrArg (fun z : ℂˣ => (z : ℂ)) (map_zpow χ.toHomUnits ζ k)
  simpa only [MonoidHom.coe_toHomUnits, Units.val_zpow_eq_zpow_val] using h

end LocalField

open Classical in
/-- The two fixed-space dimensions and the trace of the basic rotation
determine the traces of all normalized parahoric rotation tests. -/
def IwahoriRotationPowersTraceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F (m + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
    letI : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
    haveI : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
    ∀ (π : 𝒪[F]) (hπ : Irreducible π) (V : Type v) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear (m + 1) F) V) (hρ : IsAdmissible ρ)
      (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure],
    let I := BlockShape.singletons (m + 1)
    Module.finrank ℂ (fixedVectors ρ (rotationParahoric hπ I).toSubgroup) = 1 →
    (∀ B : BlockShape (m + 1), B ≠ I →
      Module.finrank ℂ (fixedVectors ρ (rotationParahoric hπ B).toSubgroup) = 0) →
    ∀ (B : BlockShape (m + 1)) (k : ℤ),
      Character.distribution μ ρ hρ (normalizedRotationTest hπ B μ k) =
        if B = I then
          Character.distribution μ ρ hρ (normalizedRotationTest hπ I μ 1) ^ k
        else 0

/-- On the fixed line the rotation acts by a scalar. On every other
parahoric the assumed zero fixed space makes its averaged test act by zero. -/
theorem iwahoriRotationPowersTrace : IwahoriRotationPowersTraceStatement.{u, v} := by
  classical
  intro F _ _ _ _ m π hπ V _ _ ρ hρ μ _ I hI hB B k
  let := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) F) := borel _
  let : BorelSpace (GeneralLinear (m + 1) F) := ⟨rfl⟩
  by_cases h : B = I
  · subst B
    rw [ite_eq_left rfl]
    exact distribution_normalizedRotationTest_singletons_zpow hπ ρ hρ μ hI k
  · rw [ite_eq_right h]
    exact distribution_normalizedRotationTest_of_no_fixed hπ ρ hρ μ B k (hB B h)

end Langlands.BaseChange
