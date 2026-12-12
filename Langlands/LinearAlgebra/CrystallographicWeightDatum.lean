import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open Function Module Set Submodule

namespace Langlands.LinearAlgebra

variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic]

/-- Restrict integral root combinations to the dual of the coroot lattice. -/
def rootLatticeToWeightLattice : P.rootSpan ℤ →ₗ[ℤ] Dual ℤ (P.corootSpan ℤ) :=
  LinearMap.restrictScalarsRange₂ (R := K)
    (P.rootSpan ℤ).subtype (P.corootSpan ℤ).subtype (Algebra.linearMap ℤ K)
    (FaithfulSMul.algebraMap_injective ℤ K) P.toLinearMap
    (fun x y => P.toLinearMap_apply_apply_mem_range_algebraMap ℤ x x.2 y y.2)

theorem algebraMap_rootLatticeToWeightLattice_apply (x : P.rootSpan ℤ) (y : P.corootSpan ℤ) :
    algebraMap ℤ K (rootLatticeToWeightLattice P x y) = P.toLinearMap x.val y.val := by
  change (Algebra.linearMap ℤ K) (rootLatticeToWeightLattice P x y) = _
  exact LinearMap.restrictScalarsRange₂_apply _ _ _ _ _ _ _ _

variable [Finite ι]

private theorem rootLatticeToWeightLattice_injective_on_roots :
    Injective (fun i => rootLatticeToWeightLattice P (P.rootSpanMem ℤ i)) := by
  intro i j h
  have hpair (k : ι) : P.pairing i k = P.pairing j k := by
    have h' := congrArg (fun w : Dual ℤ (P.corootSpan ℤ) =>
      algebraMap ℤ K (w (P.corootSpanMem ℤ k))) h
    rw [algebraMap_rootLatticeToWeightLattice_apply,
      algebraMap_rootLatticeToWeightLattice_apply] at h'
    exact h'
  exact (P.pairing_two_two_iff i j).mp
    ⟨(hpair j).trans (P.pairing_same j), (hpair i).symm.trans (P.pairing_same i)⟩

/-- The weight lattice and coroot lattice give an integral root datum
    for a crystallographic root pairing over a field. -/
def crystallographicWeightDatum :
    RootDatum ι (Dual ℤ (P.corootSpan ℤ)) (P.corootSpan ℤ) :=
  letI : Module.IsTorsionFree ℤ N :=
    Module.IsTorsionFree.comap (algebraMap ℤ K)
      (fun z hz => by
        apply isRegular_iff_ne_zero.mpr
        simpa only [map_zero] using
          (FaithfulSMul.algebraMap_injective ℤ K).ne (isRegular_iff_ne_zero.mp hz))
      (fun z x => by
        change (z : K) • x = z • x
        exact Int.cast_smul_eq_zsmul K z x)
  letI : Module.Free ℤ (P.corootSpan ℤ) := Module.free_of_finite_type_torsion_free'
  let w (i : ι) := rootLatticeToWeightLattice P (P.rootSpanMem ℤ i)
  let c (i : ι) := P.corootSpanMem ℤ i
  { toLinearMap := LinearMap.id
    root := ⟨w, rootLatticeToWeightLattice_injective_on_roots P⟩
    coroot := ⟨c, fun _ _ h => P.coroot.injective (congrArg Subtype.val h)⟩
    root_coroot_two := fun i => by
      change w i (c i) = 2
      apply (FaithfulSMul.algebraMap_injective ℤ K)
      dsimp only [w, c]
      rw [algebraMap_rootLatticeToWeightLattice_apply, map_ofNat]
      exact P.pairing_same i
    reflectionPerm := P.reflectionPerm
    reflectionPerm_root := fun i j => by
      apply LinearMap.ext
      intro y
      change (w j - w j (c i) • w i) y = w (P.reflectionPerm i j) y
      apply (FaithfulSMul.algebraMap_injective ℤ K)
      rw [LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul, map_sub, map_mul]
      simp only [w, c, algebraMap_rootLatticeToWeightLattice_apply]
      have h := congrArg (fun z : M => P.toLinearMap z y.val) (P.reflectionPerm_root i j)
      change P.toLinearMap (P.root j - P.toLinearMap (P.root j) (P.coroot i) • P.root i) y.val =
        P.toLinearMap (P.root (P.reflectionPerm i j)) y.val at h
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
      have hp : algebraMap ℤ K (w j (c i)) = P.toLinearMap (P.root j) (P.coroot i) :=
        algebraMap_rootLatticeToWeightLattice_apply P (P.rootSpanMem ℤ j) (c i)
      rw [← hp] at h
      exact h
    reflectionPerm_coroot := fun i j => by
      change c j - w i (c j) • c i = c (P.reflectionPerm i j)
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul K]
      have h : (w i (c j) : K) = P.toLinearMap (P.root i) (P.coroot j) :=
        algebraMap_rootLatticeToWeightLattice_apply P (P.rootSpanMem ℤ i) (c j)
      rw [h]
      exact P.reflectionPerm_coroot i j }

@[simp]
theorem crystallographicWeightDatum_root (i : ι) :
    (crystallographicWeightDatum P).root i = rootLatticeToWeightLattice P (P.rootSpanMem ℤ i) := rfl

@[simp]
theorem crystallographicWeightDatum_coroot (i : ι) :
    (crystallographicWeightDatum P).coroot i = P.corootSpanMem ℤ i := rfl

@[simp]
theorem crystallographicWeightDatum_reflectionPerm (i : ι) :
    (crystallographicWeightDatum P).reflectionPerm i = P.reflectionPerm i := rfl

theorem algebraMap_crystallographicWeightDatum_pairing (i j : ι) :
    algebraMap ℤ K ((crystallographicWeightDatum P).pairing i j) = P.pairing i j :=
  algebraMap_rootLatticeToWeightLattice_apply P (P.rootSpanMem ℤ i) (P.corootSpanMem ℤ j)

@[simp]
theorem crystallographicWeightDatum_pairing (i j : ι) :
    (crystallographicWeightDatum P).pairing i j = P.pairingIn ℤ i j :=
  (FaithfulSMul.algebraMap_injective ℤ K) (by
    rw [algebraMap_crystallographicWeightDatum_pairing, P.algebraMap_pairingIn])

instance crystallographicWeightDatum_isReduced [P.IsReduced] :
    (crystallographicWeightDatum P).IsReduced where
  eq_or_eq_neg i j h := by
    have h' : ¬ LinearIndependent K ![P.root i, P.root j] := by
      rw [P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ]
      rw [(crystallographicWeightDatum P).linearIndependent_iff_coxeterWeight_ne_four] at h
      simpa only [RootPairing.coxeterWeightIn, RootPairing.coxeterWeight,
        crystallographicWeightDatum_pairing] using h
    rcases RootPairing.IsReduced.eq_or_eq_neg i j h' with heq | heq
    · left
      exact congrArg (rootLatticeToWeightLattice P) (Subtype.ext heq)
    · right
      rw [crystallographicWeightDatum_root, crystallographicWeightDatum_root, ← map_neg]
      exact congrArg (rootLatticeToWeightLattice P) (Subtype.ext heq)

end Langlands.LinearAlgebra
