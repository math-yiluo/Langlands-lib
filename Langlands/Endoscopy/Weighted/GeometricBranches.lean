import Langlands.Endoscopy.Weighted.CyclicLang
import Langlands.Endoscopy.Weighted.GeometricTruncation

/-! # The geometric adelic quotient in branch coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open Filter
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  (S : ∀ i, LangSubgroup (G i)) (n : V → ℕ)

/-- The geometric branches at places of degrees `n i + 1`. -/
abbrev Branch := Σ i, Fin (n i + 1)

/-- The Lang subgroup for the restricted product over places, with cyclic Frobenius
on the branches of each place. -/
abbrev geometricProduct := restricted (fun i => (S i).cycle (n i))

local notation "G₀" => Adeles (fun i => cycle (S i) (n i))
local notation "H₀" => geometricProduct S n
local notation "Q₀" => (G₀ ⧸ integral H₀)

/-- Projection to the quotient by the full integral subgroup at a geometric branch. -/
def branchCoset (x : Q₀) (b : Branch n) : G b.1 ⧸ (S b.1).integral :=
  Quotient.map' (fun g : G₀ => g b.1 b.2) (fun g h e => by
    rw [QuotientGroup.leftRel_apply] at e ⊢
    exact e b.1 b.2) x

theorem branchCoset_mk (g : G₀) (b : Branch n) :
    branchCoset S n (QuotientGroup.mk g) b = QuotientGroup.mk (g b.1 b.2) := rfl

theorem branchCoset_smul (g : G₀) (x : Q₀) (b : Branch n) :
    branchCoset S n (g • x) b = g b.1 b.2 • branchCoset S n x b := by
  induction x using QuotientGroup.induction_on with
  | _ h => rfl

theorem branchCoset_frob_zero (x : Q₀) (i : V) :
    branchCoset S n ((H₀).frobCoset x) ⟨i, 0⟩ =
      (S i).frobCoset (branchCoset S n x ⟨i, Fin.last (n i)⟩) := by
  induction x using QuotientGroup.induction_on with
  | _ h => rfl

theorem branchCoset_frob_succ (x : Q₀) (i : V) (j : Fin (n i)) :
    branchCoset S n ((H₀).frobCoset x) ⟨i, j.succ⟩ =
      branchCoset S n x ⟨i, j.castSucc⟩ := by
  induction x using QuotientGroup.induction_on with
  | _ h => exact congrArg QuotientGroup.mk (CyclicTwists.rotate_succ (S i).frob (h i) j)

theorem branchCoset_ext {x y : Q₀} (e : ∀ b, branchCoset S n x b = branchCoset S n y b) :
    x = y := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    induction y using QuotientGroup.induction_on with
    | _ h =>
      rw [QuotientGroup.eq]
      intro i j
      exact QuotientGroup.eq.mp (e ⟨i, j⟩)

/-- The restricted product condition gives finite support over all branches. -/
theorem branchCoset_finite (x : Q₀) :
    {b | branchCoset S n x b ≠ QuotientGroup.mk 1}.Finite := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    have hf := eventually_cofinite.mp g.property
    have he := hf.biUnion (t := fun i => Set.range (Sigma.mk (β := fun i => Fin (n i + 1)) i))
      (fun i _ => Set.finite_range _)
    apply he.subset
    rintro ⟨i,j⟩ hx
    refine Set.mem_iUnion₂.mpr ⟨i, ?_, j, rfl⟩
    intro hi
    apply hx
    rw [branchCoset_mk, eq_comm, QuotientGroup.eq, inv_one, one_mul]
    exact hi j

/-- Branch families equal to the identity coset away from finitely many branches. -/
abbrev BranchFamily :=
  {x : ∀ b : Branch n, G b.1 ⧸ (S b.1).integral // {b | x b ≠ QuotientGroup.mk 1}.Finite}

private theorem branch_out_integral (x : BranchFamily S n) :
    ∀ᶠ i in cofinite, (fun j : Fin (n i + 1) => (x.val ⟨i,j⟩).out) ∈
      ((S i).cycle (n i)).integral := by
  filter_upwards [(x.property.image Sigma.fst).eventually_cofinite_notMem] with i hi
  intro j
  have he : x.val ⟨i,j⟩ = QuotientGroup.mk 1 := by
    by_contra h
    exact hi ⟨⟨i,j⟩, h, rfl⟩
  have hh := he.symm.trans (QuotientGroup.out_eq' _).symm
  rw [QuotientGroup.eq, inv_one, one_mul] at hh
  exact hh

/-- The geometric adelic quotient identifies with finitely supported local coset tuples. -/
def branchEquiv : Q₀ ≃ BranchFamily S n where
  toFun x := ⟨branchCoset S n x, branchCoset_finite S n x⟩
  invFun x := QuotientGroup.mk (RestrictedProduct.mk (fun i j => (x.val ⟨i,j⟩).out)
    (branch_out_integral S n x) : G₀)
  left_inv x := branchCoset_ext S n fun b => QuotientGroup.out_eq' (branchCoset S n x b)
  right_inv x := Subtype.ext (funext fun b => QuotientGroup.out_eq' (x.val b))

end Langlands.Endoscopy.Weighted.LangSubgroup
