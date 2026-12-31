import Langlands.Endoscopy.Weighted.GeometricBranches
import Langlands.Endoscopy.Weighted.CyclicOrbitLabels

/-! # Branch coordinates for the geometric integral locus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  (S : ∀ i, LangSubgroup (G i)) (n : V → ℕ)

local notation "S₀" => (fun i => cycle (S i) (n i))
local notation "Q₀" => (Adeles S₀ ⧸ integral (geometricProduct S n))

theorem branchCoset_localize (x : Q₀) (i : V) (j : Fin (n i + 1)) :
    branchCoset S n x ⟨i,j⟩ = (S i).fullCoordinate (n i) j (geometricLocalize S₀ x i) := by
  induction x using QuotientGroup.induction_on with
  | _ g => rw [geometricLocalize_mk]; rfl

namespace IndexedOrbits
variable {S} {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  {Y : V → Type w} [∀ i, AddCommGroup (Y i)]
  (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))
  (H : ∀ i, (O i).orbits.GeometricTest)

local notation "O₀" => (fun i => IndexedOrbits.cycle (O i) (n i))
local notation "R₀" => family O₀
local notation "T₀" => familyTest O₀ (fun i => cycleTest (O i) (n i) (H i))

theorem geometricIntegral_iff_branch (x : Q₀) :
    (R₀).geometricIntegral T₀ x ↔ ∀ b : Branch n, (H b.1).keep (branchCoset S n x b) := by
  change (∀ i j, (H i).keep ((S i).fullCoordinate (n i) j (geometricLocalize S₀ x i))) ↔ _
  simp only [Sigma.forall, branchCoset_localize]

/-- Finite support is measured in the ambient cosets, so this type makes sense even
at exceptional places where the origin fails the local test. -/
abbrev IntegralBranches :=
  {x : ∀ b : Branch n, {y // (H b.1).keep y} // {b | (x b).val ≠ QuotientGroup.mk 1}.Finite}

/-- The simultaneous lattice condition at the full integral level splits into the
individual branch conditions. -/
def integralBranchEquiv : {x : Q₀ // (R₀).geometricIntegral T₀ x} ≃ IntegralBranches n O H :=
  ((branchEquiv S n).subtypeEquiv (q := fun z => ∀ b, (H b.1).keep (z.val b))
    (geometricIntegral_iff_branch n O H)).trans {
      toFun x := ⟨fun b => ⟨x.val.val b, x.property b⟩, x.val.property⟩
      invFun x := ⟨⟨fun b => (x.val b).val, x.property⟩, fun b => (x.val b).property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

theorem integralBranchEquiv_apply (x : {x : Q₀ // (R₀).geometricIntegral T₀ x}) (b : Branch n) :
    (((integralBranchEquiv n O H x).val b).val) = branchCoset S n x.val b := rfl

theorem branchCoset_embed (a : (R₀).center) (x : Q₀) (b : Branch n) :
    branchCoset S n ((R₀).embed a • x) b =
      (O b.1).orbits.embed (a b.1 b.2) • branchCoset S n x b :=
  branchCoset_smul S n _ x b

end IndexedOrbits
end Langlands.Endoscopy.Weighted.LangSubgroup
