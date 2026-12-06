import Langlands.Algebra.RankOneMatrixCasimir
import Langlands.Algebra.RankOneMatrixPositiveCoinvariants
import Langlands.Representation.Archimedean.EnvelopingLinearDual
import Langlands.Representation.Archimedean.Kostant.Transport
import Langlands.Representation.Archimedean.LowerVermaRegularWeight
import Mathlib.Algebra.Lie.Matrix

/-! # The split spectrum of the positive rank-one coinvariants -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.RankOneMatrix

open Langlands.Archimedean
open Langlands.Archimedean.VermaGL
open Langlands.Archimedean.ComplexLinkedLanglandsQuotientDuality (tr)
open Langlands.Algebra.LieEnvelopingEquiv
open Langlands.Algebra.UniversalEnveloping (lieActionSpan)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "H" => splitElement a b
local notation "E" => fun i j : Fin (r + 2) => Matrix.single i j (1 : ℂ)

variable (π : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The span of the images of the positive root operators in the rank-one grading. -/
abbrev positiveCoinvariantSpan : Submodule ℂ V := lieActionSpan (π.comp (positive a b).incl)

private theorem action_mem_positiveCoinvariantSpan (X : positive a b) (v : V) :
    π (X : Mat) v ∈ positiveCoinvariantSpan π :=
  Submodule.mem_iSup_of_mem X ⟨v, rfl⟩

private theorem preserves_positiveCoinvariantSpan (X : Mat)
    (hX : ∀ Y : positive a b, ⁅X, (Y : Mat)⁆ ∈ positive a b) :
    positiveCoinvariantSpan π ≤ (positiveCoinvariantSpan π).comap (π X) := by
  refine iSup_le fun Y => ?_
  rintro _ ⟨v, rfl⟩
  have hl : π X * π (Y : Mat) - π (Y : Mat) * π X = π ⁅X, (Y : Mat)⁆ :=
    (π.map_lie X (Y : Mat)).symm
  have he := LinearMap.congr_fun hl v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_eq_iff_eq_add] at he
  change π X (π ↑Y v) ∈ positiveCoinvariantSpan π
  rw [he]
  exact (positiveCoinvariantSpan π).add_mem
    (action_mem_positiveCoinvariantSpan π ⟨_, hX Y⟩ v)
    (action_mem_positiveCoinvariantSpan π Y (π X v))

/-- The split element acts on the quotient by the positive Lie operators. -/
def positiveCoinvariantSplit : Module.End ℂ (V ⧸ positiveCoinvariantSpan π) :=
  (positiveCoinvariantSpan π).mapQ (positiveCoinvariantSpan π) (π H)
    (preserves_positiveCoinvariantSpan π H lie_splitElement_mem_positive)

@[simp] theorem positiveCoinvariantSplit_mkQ (v : V) :
    positiveCoinvariantSplit π ((positiveCoinvariantSpan π).mkQ v) =
      (positiveCoinvariantSpan π).mkQ (π H v) := rfl

private theorem exists_dual_eigenfunctional {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    [FiniteDimensional ℂ Q] (T : Module.End ℂ Q) {δ : ℂ}
    (hδ : T.HasEigenvalue δ) :
    ∃ f : Module.Dual ℂ Q, f ≠ 0 ∧ ∀ v, f (T v) = δ * f v := by
  obtain ⟨v, hv⟩ := hδ.exists_hasEigenvector
  let R := LinearMap.range (T - δ • 1)
  have hR : R ≠ ⊤ := by
    intro h
    have hi := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp h)
    apply hv.2
    apply hi
    simp [hv.apply_eq_smul]
  have hAnn : R.dualAnnihilator ≠ ⊥ := by simpa using hR
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAnn
  refine ⟨f, hf0, fun w => sub_eq_zero.mp ?_⟩
  have hz := (Submodule.mem_dualAnnihilator f).mp hf _ (LinearMap.mem_range_self _ w)
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_sub, map_smul, smul_eq_mul] using hz

private theorem weight_antitone : Antitone (weight a b) := by
  intro i j hij
  obtain h | rfl := lt_or_eq_of_le hij
  · have hj : j ≠ a := ne_of_gt ((Fin.zero_le i).trans_lt h)
    have hi : i ≠ b := ne_of_lt (h.trans_le (Fin.le_last j))
    exact (weight_le_zero hj).trans (zero_le_weight hi)
  · exact le_rfl

private theorem lie_matrixUnit_mem_positive_of_weight_eq {i j : Fin (r + 2)}
    (hij : weight a b i = weight a b j) (Y : positive a b) :
    ⁅E i j, (Y : Mat)⁆ ∈ positive a b := by
  intro p q hpq
  rw [Ring.lie_def, Matrix.sub_apply]
  suffices (E i j * (Y : Mat)) p q = 0 ∧ ((Y : Mat) * E i j) p q = 0 by
    rw [this.1, this.2, sub_zero]
  constructor
  · by_cases hi : p = i
    · subst p
      rw [Matrix.single_mul_apply_same, mem_positive.mp Y.2 j q (hij ▸ hpq), mul_zero]
    · exact Matrix.single_mul_apply_of_ne (1 : ℂ) i j p q hi _
  · by_cases hj : q = j
    · subst q
      rw [Matrix.mul_single_apply_same, mem_positive.mp Y.2 p i (hij.symm ▸ hpq), zero_mul]
    · exact Matrix.mul_single_apply_of_ne (1 : ℂ) i j p q hj _

private theorem splitElement_eq_matrixUnit_sub :
    H = E a a - E b b := by
  change H = Matrix.single a a 1 - Matrix.single b b 1
  rw [← Matrix.diagonal_single, ← Matrix.diagonal_single, Matrix.diagonal_sub]
  change Matrix.diagonal (fun i => (weight a b i : ℂ)) = _
  apply congrArg Matrix.diagonal
  funext i
  have hab : a ≠ b := by simp [Fin.ext_iff]
  by_cases hia : i = a
  · subst i
    simp [weight, hab]
  · by_cases hib : i = b
    · subst i
      simp [weight, Ne.symm hab]
    · simp [weight, hia, hib]

set_option maxHeartbeats 600000 in
/-- A split eigenvalue on the positive coinvariants cannot have critical real part
when the matrix Lie action has the scalar central character of a finite-dimensional module. -/
theorem re_ne_of_hasEigenvalue_positiveCoinvariantSplit
    [FiniteDimensional ℂ (V ⧸ positiveCoinvariantSpan π)]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (σ : Mat →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hcentral : ∀ z : center (r + 2), ∃ c : ℂ, lift ℂ π z = c • 1 ∧ lift ℂ σ z = c • 1)
    {δ : ℂ} (hδ : (positiveCoinvariantSplit π).HasEigenvalue δ) :
    δ.re ≠ (r + 1 : ℕ) := by
  let P := positiveCoinvariantSpan π
  let S := P.dualAnnihilator ⊓ Module.End.eigenspace (π H).dualMap δ
  have hS : S ≠ ⊥ := by
    obtain ⟨f, hf, hfδ⟩ := exists_dual_eigenfunctional (positiveCoinvariantSplit π) hδ
    let g := P.mkQ.dualMap f
    have hg : g ∈ S := by
      refine ⟨?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
      · exact P.range_dualMap_mkQ_eq ▸ LinearMap.mem_range_self P.mkQ.dualMap f
      · ext v
        change f (P.mkQ (π H v)) = δ * f (P.mkQ v)
        rw [← positiveCoinvariantSplit_mkQ]
        exact hfδ _
    intro hbot
    rw [hbot, Submodule.mem_bot] at hg
    exact hf (LinearMap.dualMap_injective_of_surjective P.mkQ_surjective
      (hg.trans (map_zero P.mkQ.dualMap).symm))
  let : FiniteDimensional ℂ P.dualAnnihilator :=
    Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  let : FiniteDimensional ℂ S :=
    FiniteDimensional.of_injective _ (Submodule.inclusion_injective
      (inf_le_left : S ≤ P.dualAnnihilator))
  let e : Mat ≃ₗ⁅ℂ⁆ Mat := Matrix.reindexLieEquiv Fin.revPerm
  let A := lift ℂ ((linearDualLie π).comp e.symm.toLieHom)
  let B := lift ℂ ((linearDualLie σ).comp e.symm.toLieHom)
  have hcentral' (z : center (r + 2)) : ∃ c : ℂ, A z = c • 1 ∧ B z = c • 1 := by
    let u := (enveloping e).symm z.val
    obtain ⟨c, hπ, hσ⟩ := hcentral
      ⟨tr u, envelopingTranspose_mem_center (Kostant.mem_center_enveloping_symm e z.2)⟩
    have hu : enveloping e u = z.val := AlgEquiv.apply_symm_apply _ _
    have hπ' := Kostant.envelopingAction_comp_enveloping e (linearDualLie π) u
    have hσ' := Kostant.envelopingAction_comp_enveloping e (linearDualLie σ) u
    rw [hu] at hπ' hσ'
    exact ⟨c, hπ'.trans (lift_linearDualLie_eq_smul_one π u hπ),
      hσ'.trans (lift_linearDualLie_eq_smul_one σ u hσ)⟩
  have hA (i j : Fin (r + 2)) (f : Module.Dual ℂ V) (v : V) :
      A (unitU (r + 2) i j) f v = -f (π (E i.rev j.rev) v) := by
    have hr : e.symm (E i j) = E i.rev j.rev := by
      simp [e, Matrix.reindexLieEquiv_symm, Matrix.reindexLieEquiv_apply, Matrix.reindex_apply]
    simp only [A, lift_ι_apply, LieHom.comp_apply, LieEquiv.coe_coe, hr,
      linearDualLie_apply_apply]
  have heval {f : Module.Dual ℂ V} (hf : f ∈ S) (v : V) :
      f (π H v) = δ * f v :=
    LinearMap.congr_fun (Module.End.mem_eigenspace_iff.mp hf.2) v
  have hstable (i j : Fin (r + 2)) (hij : j ≤ i) (f : Module.Dual ℂ V) (hf : f ∈ S) :
      A (unitU (r + 2) i j) f ∈ S := by
    let X := E i.rev j.rev
    have hle : weight a b j.rev ≤ weight a b i.rev := weight_antitone (Fin.rev_le_rev.mpr hij)
    obtain hlt | heq := lt_or_eq_of_le hle
    · have hzero : A (unitU (r + 2) i j) f = 0 := by
        ext v
        have hz : f (π X v) = 0 := (Submodule.mem_dualAnnihilator f).mp hf.1 _
          (action_mem_positiveCoinvariantSpan π ⟨X, single_mem_positive hlt 1⟩ v)
        rw [hA]
        change -f (π X v) = 0
        rw [hz, neg_zero]
      rw [hzero]
      exact S.zero_mem
    · refine ⟨?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
      · apply (Submodule.mem_dualAnnihilator _).mpr
        intro v hv
        rw [hA, (Submodule.mem_dualAnnihilator f).mp hf.1 _
          (preserves_positiveCoinvariantSpan π X
            (lie_matrixUnit_mem_positive_of_weight_eq heq.symm) hv), neg_zero]
      · have hcomm : π X * π H = π H * π X := by
          have h := π.map_lie H X
          dsimp only [X] at h
          rw [lie_splitElement_single, heq, sub_self, Int.cast_zero, zero_smul, map_zero,
            Ring.lie_def] at h
          exact (sub_eq_zero.mp h.symm).symm
        ext v
        have hv : π X (π H v) = π H (π X v) := LinearMap.congr_fun hcomm v
        change A (unitU (r + 2) i j) f (π H v) = δ * A (unitU (r + 2) i j) f v
        rw [hA, hA, hv, heval hf, mul_neg]
  obtain ⟨f, hf, hf0, lam, hlam⟩ := VermaShifted.exists_isLowerWeightVector A S hS hstable
  have hdist := VermaShifted.injective_re_shifted_of_same_centralAction A B hcentral' hf0 hlam
  have hdiff : (lam a - lam b) • f = δ • f := by
    rw [sub_smul, ← hlam.2 a, ← hlam.2 b]
    ext v
    simp only [LinearMap.sub_apply, hA, LinearMap.smul_apply, smul_eq_mul, Fin.rev_zero,
      Fin.rev_last]
    rw [← heval hf, splitElement_eq_matrixUnit_sub, map_sub, LinearMap.sub_apply, map_sub]
    ring
  have hd := congrArg Complex.re (smul_left_injective ℂ hf0 hdiff)
  have hab : a ≠ b := by simp [Fin.ext_iff]
  intro hδre
  apply hab (hdist _)
  simp only [Complex.sub_re, hδre] at hd
  simpa only [Fin.val_zero, Fin.val_last, Nat.cast_zero, add_zero] using
    (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)

end Langlands.Algebra.RankOneMatrix
