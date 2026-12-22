import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenFlags
import Langlands.Endoscopy.Classical.TitsPinningProof

/-! # Transporting Borel pairs inside matrix Levis -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive SelfDualBlocks SmoothModel ClassicalTits
open scoped _root_.Matrix

variable {N : ℕ} {K : Type*} [Field K] {G : Type*} [Group G]

/-- Transport of the two Levi groups together with their upper triangular and diagonal pair
in given splitting coordinates. -/
def Based (read : G → Matrix (Fin N) (Fin N) K) (L M : Subgroup G) (g : G) : Prop :=
  Transports L M g ∧ ∀ x ∈ L,
    ((∀ i j, j < i → read x i j = 0) ↔ ∀ i j, j < i → read (g*x*g⁻¹) i j = 0) ∧
    (Matrix.IsDiag (read x) ↔ Matrix.IsDiag (read (g*x*g⁻¹)))

/-- The representative in splitting coordinates, including independence of the reduced word. -/
def Pinned {k : Kind} {n : ℕ} (a : Signed n) (X : Square k n K) : Prop :=
  X = matrix k K a ∧ (∃ W : List (Simple k n), Reduced (connectedPart k a) W) ∧
    ∀ W : List (Simple k n), Reduced (connectedPart k a) W →
      X = (W.map (Simple.pinned K)).prod * componentMatrix K k a

theorem pinned_of_eq [CharZero K] {k : Kind} {n : ℕ} {a : Signed n} (h : a.valid k)
    {X : Square k n K} (he : X = matrix k K a) : Pinned (k := k) a X := by
  obtain ⟨ex, eq⟩ := pinnedMatrix k n a h
  exact ⟨he, ex, fun W hW => he.trans (eq K W hW)⟩

variable {l t : Fin N → ℤ} {p : Equiv.Perm (Fin N)}

/-- A coordinate permutation identifies the two partitions and is increasing within each
source block. No condition on the order of the blocks is imposed. -/
def BasedPermutation (l t : Fin N → ℤ) (p : Equiv.Perm (Fin N)) : Prop :=
  (∀ i j, l i = l j ↔ t (p i) = t (p j)) ∧ ∀ i j, l i = l j → i < j → p i < p j

theorem monomial_zero (p : Equiv.Perm (Fin N)) (c : Fin N → Kˣ)
    {X Y : Matrix (Fin N) (Fin N) K} (he : Y * (monomial p c).val = (monomial p c).val * X)
    (i j : Fin N) : Y (p i) (p j) = 0 ↔ X i j = 0 := by
  have e := congrArg (fun A : Matrix (Fin N) (Fin N) K => A (p i) j) he
  simp only [Matrix.mul_apply, monomial_apply, p.injective.eq_iff, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  simpa only [mul_eq_zero, Units.ne_zero, or_false, false_or] using Iff.of_eq (congrArg (· = (0 : K)) e)

theorem block_iff {X Y : Matrix (Fin N) (Fin N) K}
    (hl : ∀ i j, l i = l j ↔ t (p i) = t (p j))
    (hz : ∀ i j, Y (p i) (p j) = 0 ↔ X i j = 0) :
    IsBlockDiagonal t Y ↔ IsBlockDiagonal l X := by
  constructor
  · exact fun h i j hij => (hz i j).mp (h _ _ (mt (hl i j).mpr hij))
  · intro h i j hij
    obtain ⟨i, rfl⟩ := p.surjective i
    obtain ⟨j, rfl⟩ := p.surjective j
    exact (hz i j).mpr (h _ _ (mt (hl i j).mp hij))

theorem diag_iff {X Y : Matrix (Fin N) (Fin N) K}
    (hz : ∀ i j, Y (p i) (p j) = 0 ↔ X i j = 0) : Matrix.IsDiag X ↔ Matrix.IsDiag Y := by
  constructor
  · intro h i j hij
    obtain ⟨i, rfl⟩ := p.surjective i
    obtain ⟨j, rfl⟩ := p.surjective j
    exact (hz i j).mpr (h (mt (congrArg p) hij))
  · exact fun h i j hij => (hz i j).mp (h (p.injective.ne hij))

theorem BasedPermutation.upper (hp : BasedPermutation l t p)
    {X Y : Matrix (Fin N) (Fin N) K} (hx : IsBlockDiagonal l X)
    (hz : ∀ i j, Y (p i) (p j) = 0 ↔ X i j = 0) :
    (∀ i j, j < i → X i j = 0) ↔ ∀ i j, j < i → Y i j = 0 := by
  constructor
  · intro h i j hij
    obtain ⟨i, rfl⟩ := p.surjective i
    obtain ⟨j, rfl⟩ := p.surjective j
    apply (hz i j).mpr
    by_cases he : l i = l j
    · apply h
      rcases lt_trichotomy i j with hlt | rfl | hlt
      · exact False.elim ((hp.2 i j he hlt).not_ge hij.le)
      · exact False.elim (lt_irrefl _ hij)
      · exact hlt
    · exact hx _ _ he
  · intro h i j hij
    by_cases he : l i = l j
    · exact (hz i j).mp (h _ _ (hp.2 _ _ he.symm hij))
    · exact hx _ _ he

section Smooth

variable {L : Type*} [RCLike L] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) L)]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) L) G} {P : FlagPair R l} {Q : FlagPair R t}
  {g : G} {c : Fin N → Lˣ}

theorem based_of_monomial (hl : P.HasScalarSplit) (ht : Q.HasScalarSplit)
    (hp : BasedPermutation l t p) (hg : R.toUnits g = monomial p c) :
    Based (fun x => (R.toUnits x).val) P.pair.leviSubgroup Q.pair.leviSubgroup g := by
  have hz (x : G) (i j : Fin N) : (R.toUnits (g * x * g⁻¹)).val (p i) (p j) = 0 ↔
      (R.toUnits x).val i j = 0 := by
    apply monomial_zero p c _ i j
    rw [← hg, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
  constructor
  · intro x
    rw [P.mem_levi_iff_of_scalar hl, Q.mem_levi_iff_of_scalar ht]
    exact block_iff hp.1 (hz x)
  · exact fun x hx => ⟨hp.upper (P.block_of_mem_levi hx) (hz x), diag_iff (hz x)⟩

/-- The smooth lift of an ordered block permutation with its specified coefficients. -/
def basedLift (hl : P.HasScalarSplit) (ht : Q.HasScalarSplit)
    (hp : BasedPermutation l t p) (hg : R.toUnits g = monomial p c) :
    WeylLift P.pair Q.pair := WeylLift.ofLevi (based_of_monomial hl ht hp hg).1

end Smooth
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
