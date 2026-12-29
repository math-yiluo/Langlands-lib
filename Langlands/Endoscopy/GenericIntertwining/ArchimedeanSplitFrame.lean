import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenCoordinates

/-! # Reading pinned representatives and split diagonals in a common basis -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight ClassicalForm
open scoped _root_.Matrix Classical

variable {n : ℕ} {κ : Kind} {L M : Levi κ n} {p : Signed n}
  {K E : Type*} [RCLike K] [RCLike E] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {F : Frame κ n E G}

/-- The splitting coordinates of a matrix group, with the original
representation on the left of the change of basis. -/
structure SplitFrame (R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G)
    (F : Frame κ n E G) where
  emb : K →+* E
  basis : (Matrix (Coord κ n) (Coord κ n) E)ˣ
  read : ∀ g, emb.mapMatrix (R.toUnits g).val * basis.val = basis.val * F.read g

namespace SplitFrame

variable (D : SplitFrame R F)

/-- Changing to the splitting basis preserves the integral central diagonals. -/
def Respects (L : Levi κ n) : Prop :=
  ∀ y ∈ L.splitCenter, splitMatrix κ E y * D.basis.val = D.basis.val * splitMatrix κ E y

private theorem cancel {X Y : Matrix (Coord κ n) (Coord κ n) K}
    (he : D.emb.mapMatrix X * D.basis.val = D.emb.mapMatrix Y * D.basis.val) : X = Y := by
  have e := congrArg (· * (D.basis⁻¹).val) he
  simp only [mul_assoc, Units.mul_inv, mul_one] at e
  ext i j
  exact D.emb.injective (congrArg (fun Z => Z i j) e)

include D in
theorem faithful : F.Faithful := by
  refine ⟨fun g h he => R.toUnits_injective (Units.ext (D.cancel ?_)), ?_, fun g h => ?_⟩
  · rw [D.read, D.read, he]
  · have he := D.read 1
    rw [map_one, Units.val_one, map_one, one_mul] at he
    have hv := congrArg ((D.basis⁻¹).val * ·) he
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hv.symm
  · have he := D.read (g * h)
    rw [map_mul, Units.val_mul, map_mul, mul_assoc, D.read, ← mul_assoc, D.read,
      mul_assoc] at he
    have hv := congrArg ((D.basis⁻¹).val * ·) he
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hv.symm

theorem map_splitMatrix (y : Lattice n) :
    D.emb.mapMatrix (splitMatrix κ K y) = splitMatrix κ E y := by
  ext i j
  change D.emb (splitMatrix κ K y i j) = _
  by_cases hij : i = j <;> simp [splitMatrix, hij]

theorem acts (hL : D.Respects L) (hM : D.Respects M) {g : G} (hp : p.valid κ)
    (ht : ∀ y ∈ L.splitCenter, p.act y ∈ M.splitCenter) (hg : F.read g = matrix κ E p) :
    ActsOnCenter L p (R.toUnits g).val := by
  intro y hy
  apply D.cancel
  rw [map_mul, map_mul, D.map_splitMatrix, D.map_splitMatrix, mul_assoc,
    hL y hy, ← mul_assoc, D.read, mul_assoc, ActsOnCenter.of_matrix hp hg y hy,
    ← mul_assoc, ← hM _ (ht y hy), mul_assoc, ← D.read, mul_assoc]

section Direct

variable {F₀ : Frame κ n K G} (h : ∀ g, F₀.read g = (R.toUnits g).val)

def direct : SplitFrame R F₀ where
  emb := RingHom.id K
  basis := 1
  read g := by rw [h, Units.val_one, mul_one, one_mul]; rfl

theorem direct_respects (L : Levi κ n) : (direct h).Respects L := by
  intro y _
  simp [direct]

end Direct

section Even

open EvenOrthogonal.MatrixModel (mid mid' rev_mid IsMiddleBlock isMiddleBlock_mul
  isMiddleBlock_wingBasis)
open EvenLift

variable {m : ℕ} {F₀ : Frame .even (m+1) ℂ (evenO m false ℝ)}
  (hf : ∀ g, F₀.read g = (EvenLift.read m g).val)

/-- Complex isotropic coordinates of the real nonsplit orthogonal group. -/
def nonsplit : SplitFrame (orthogonalReal m false) F₀ where
  emb := algebraMap ℝ ℂ
  basis := EvenLift.basis m
  read g := by
    rw [hf]
    exact congrArg Units.val (intertwine m g.val)

private theorem basis_middle (m : ℕ) : IsMiddleBlock (EvenLift.basis m).val := by
  rw [EvenLift.basis, Units.val_mul, scaling_val]
  refine isMiddleBlock_mul ?_ (isMiddleBlock_wingBasis _ _)
  intro i j h
  left
  by_contra he
  exact h (Matrix.diagonal_apply_ne _ (fun h => he (congrArg Fin.val h)))

theorem nonsplit_respects {L : Levi .even (m+1)} (hg : L.galois = swapLast (m+1)) :
    (nonsplit hf).Respects L := by
  intro y hy
  have hx := congrFun hy.1 (Fin.last m)
  simp [hg, swapLast, Signed.act] at hx
  have hz : y (Fin.last m) = 0 := by omega
  have hm (i : EvenOrthogonal.MatrixModel.Coord m) (hi : i.val = m ∨ i.val = m+1) :
      exponent .even y i = 0 := by
    rcases hi with h | h
    · rw [show i = mid m from Fin.ext h]
      change exponent .even y (left .even (Fin.last m)) = 0
      rw [exponent_left, hz]
    · rw [show i = mid' m from Fin.ext h, ← rev_mid]
      change exponent .even y (left .even (Fin.last m)).rev = 0
      rw [exponent_rev_left _ (by decide), hz, neg_zero]
  ext i j
  rw [splitMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  by_cases h : (EvenLift.basis m).val i j = 0
  · simp [nonsplit, h]
  have he : exponent .even y i = exponent .even y j := by
    rcases basis_middle m i j h with e | ⟨hi, hj⟩
    · exact congrArg _ (Fin.ext e)
    · rw [hm i hi, hm j hj]
  rw [he]

end Even
end SplitFrame
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
