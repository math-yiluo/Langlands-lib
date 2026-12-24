import Langlands.Endoscopy.TransferFactor.SL2Cocycle

/-! # Integral root coordinates for the elliptic torus of SL₂ -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor.SL2

private theorem integralPerfect : (LinearMap.mul ℤ ℤ).IsPerfPair := by
  have h : Function.Bijective (LinearMap.mul ℤ ℤ) := by
    constructor
    · intro x y e
      simpa using DFunLike.congr_fun e 1
    · intro f
      refine ⟨f 1, ?_⟩
      ext
      simp
  have he : (LinearMap.mul ℤ ℤ).flip = LinearMap.mul ℤ ℤ := by ext; simp
  exact ⟨h, he.symm ▸ h⟩

/-- The character evaluates on the first eigenvalue. The simple root is `true`. -/
def ambientPairing : RootPairing Bool ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := integralPerfect
  root := ⟨fun i => if i then 2 else -2, by decide⟩
  coroot := ⟨fun i => if i then 1 else -1, by decide⟩
  root_coroot_two := by decide
  reflectionPerm := fun _ => ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  reflectionPerm_root := by decide
  reflectionPerm_coroot := by decide

/-- Upper triangular base for the system `±2`. -/
def ambientBase : ambientPairing.Base where
  support := {true}
  linearIndepOn_root := by rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; decide
  linearIndepOn_coroot := by rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; decide
  root_mem_or_neg_mem i := by
    cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self _, rfl⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self _, rfl⟩)
  coroot_mem_or_neg_mem i := by
    cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self _, rfl⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self _, rfl⟩)

/-- The same torus as its own endoscopic group, with no roots. -/
def toralPairing : RootPairing Empty ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := integralPerfect
  root := ⟨Empty.elim, fun i => i.elim⟩
  coroot := ⟨Empty.elim, fun i => i.elim⟩
  root_coroot_two := fun i => i.elim
  reflectionPerm := Empty.elim
  reflectionPerm_root := fun i => i.elim
  reflectionPerm_coroot := fun i => i.elim

def toralBase : toralPairing.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := fun i => i.elim
  coroot_mem_or_neg_mem := fun i => i.elim

theorem toralSubpairing : IsRootSubpairing ambientPairing toralPairing :=
  ⟨rfl, fun i => i.elim⟩

theorem ambientBase_subsingleton : Subsingleton ambientBase.support := by
  change Subsingleton ↥({true} : Finset Bool)
  infer_instance

theorem ambientPairing_roots : pairingRootFinset ambientPairing = roots := by
  ext n
  simp [pairingRootFinset, roots, ambientPairing]

theorem toralPairing_roots : pairingRootFinset toralPairing = ∅ := by
  simp [pairingRootFinset]

theorem ambientPairing_coreflection (i : Bool) (n : ℤ) :
    ambientPairing.coreflection i n = -n := by
  rw [RootPairing.coreflection_apply]
  change n - (ambientPairing.root i * n) * ambientPairing.coroot i = -n
  cases i <;> simp [ambientPairing] <;> ring

theorem ambientBase_positive (n : ℤ) : basePositive ambientPairing ambientBase n ↔ n = 2 := by
  constructor
  · rintro ⟨i, rfl, hi⟩
    cases i
    · have hn : (0 : ℤ) ≤ ambientPairing.coroot false := by
        generalize ambientPairing.coroot false = x at hi ⊢
        induction hi using AddSubmonoid.closure_induction with
        | mem x hx =>
          obtain ⟨i, hi, rfl⟩ := hx
          have : i = true := Finset.mem_singleton.mp hi
          subst i
          decide
        | zero => exact le_rfl
        | add x y _ _ hx hy => exact add_nonneg hx hy
      exact False.elim (by revert hn; decide)
    · rfl
  · rintro rfl
    exact ⟨true, rfl, AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self _, rfl⟩⟩

end Langlands.Endoscopy.TransferFactor.SL2
