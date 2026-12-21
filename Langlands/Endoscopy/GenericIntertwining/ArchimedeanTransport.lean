import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSymmetry
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductProof

/-! # Stability of the signed archimedean tables from transport of block lists -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open SignedPermutation

variable {m : ℕ}

namespace RealBlocks

variable (X : Fin m → RealBlocks)

def signed (i : Index m) : RealBlocks := if i.2 then (X i.1).dual else X i.1

theorem signed_neg (i : Fin m) (a : Bool) :
    signed X (i, !a) = (signed X (i, a)).dual := by
  cases a <;> simp [signed, dual_dual]

def Preserved (w : SignedPermutation m) : Prop :=
  ∀ i, (signed X (w.act i)).blocks.Perm (signed X i).blocks

variable (a : ℝˣ) (c : NNReal) (hc : 0 < c) (Y : RealBlocks)
    (Z : Fin m → RealBlocks) (roots : Fin m → List (RankOneFields RootField))

def assembly : Assembly (constants a c hc) m where
  pair i j := TensorGrade.ofReal a c hc ((signed X i).pair (signed X j).dual)
  block i := Maximal.ofReal a c hc (X i) Y (Z i) (roots i)
  field := .real
  n₀ := Langlands.LocalFactor.Archimedean.realRank Y.blocks
  dim _ := rfl
  base _ := rfl
  swap i j := by
    change ((signed X j).pair (signed X i).dual).factor =
      ((signed X i).pair (signed X j).dual).dual.factor
    rw [pair_dual, dual_dual, pair_comm]
  flip i j b e := by
    change ((signed X (i, !b)).pair (signed X (j, !e)).dual).factor =
      ((signed X (j, e)).pair (signed X (i, b)).dual).factor
    rw [signed_neg, signed_neg, dual_dual, pair_comm]

theorem residual (hY : Y.blocks.Perm Y.dual.blocks) (i : Index m) :
    (assembly X a c hc Y Z roots).table.D i =
      ((signed X i).pair Y.dual).factor.value * (signed Z i).factor.value := by
  rcases i with ⟨i, _ | _⟩
  · rfl
  · change ((X i).pair Y.dual).dual.factor.value * (Z i).dual.factor.value =
      ((X i).dual.pair Y.dual).factor.value * (Z i).dual.factor.value
    rw [pair_dual, dual_dual, pair_perm _ _ (X i).dual Y.dual (.refl _) hY]

theorem stable (w : SignedPermutation m) (hX : Preserved X w)
    (hY : Y.blocks.Perm Y.dual.blocks) (hZ : Preserved Z w) :
    (assembly X a c hc Y Z roots).table.Stable w := by
  apply Assembly.stable
  · intro i j _
    exact pair_perm (signed X (w.act i)) (signed X (w.act j)).dual
      (signed X i) (signed X j).dual (hX i) ((hX j).map dualRealBlock)
  · intro i
    rw [residual X a c hc Y Z roots hY, residual X a c hc Y Z roots hY,
      pair_perm _ _ (signed X i) Y.dual (hX i) (.refl _), factor_perm _ _ (hZ i)]

end RealBlocks

namespace ComplexBlocks

variable (X : Fin m → ComplexBlocks)

def signed (i : Index m) : ComplexBlocks := if i.2 then (X i.1).dual else X i.1

def unitarySigned (i : Index m) : ComplexBlocks :=
  if i.2 then (X i.1).dual.conjugate else X i.1

theorem signed_neg (i : Fin m) (b : Bool) :
    signed X (i, !b) = (signed X (i, b)).dual := by
  cases b <;> simp [signed, dual_dual]

theorem unitarySigned_neg (i : Fin m) (b : Bool) :
    unitarySigned X (i, !b) = (unitarySigned X (i, b)).dual.conjugate := by
  cases b <;> simp [unitarySigned, dual_conjugate, dual_dual, conjugate_conjugate]

def Preserved (w : SignedPermutation m) : Prop :=
  ∀ i, (signed X (w.act i)).blocks.Perm (signed X i).blocks

def PreservedUnitary (w : SignedPermutation m) : Prop :=
  ∀ i, (unitarySigned X (w.act i)).blocks.Perm (unitarySigned X i).blocks

section Complex

variable (a : ℂˣ) (c : NNReal) (hc : 0 < c) (Y : ComplexBlocks)
    (Z : Fin m → ComplexBlocks) (roots : Fin m → List (RankOneFields Unit))

def assembly : Assembly (fun _ : Unit => (1 : ℂˣ)) m where
  pair i j := TensorGrade.ofComplex a c hc ((signed X i).pair (signed X j).dual)
  block i := Maximal.ofComplex a c hc (X i) Y (Z i) (roots i)
  field := ()
  n₀ := Y.blocks.length
  dim _ := rfl
  base _ := rfl
  swap i j := by
    change ((signed X j).pair (signed X i).dual).factor =
      ((signed X i).pair (signed X j).dual).dual.factor
    rw [pair_dual, dual_dual, pair_comm]
  flip i j b e := by
    change ((signed X (i, !b)).pair (signed X (j, !e)).dual).factor =
      ((signed X (j, e)).pair (signed X (i, b)).dual).factor
    rw [signed_neg, signed_neg, dual_dual, pair_comm]

theorem residual (hY : Y.blocks.Perm Y.dual.blocks) (i : Index m) :
    (assembly X a c hc Y Z roots).table.D i =
      ((signed X i).pair Y.dual).factor.value * (signed Z i).factor.value := by
  rcases i with ⟨i, _ | _⟩
  · rfl
  · change ((X i).pair Y.dual).dual.factor.value * (Z i).dual.factor.value =
      ((X i).dual.pair Y.dual).factor.value * (Z i).dual.factor.value
    rw [pair_dual, dual_dual, pair_perm _ _ (X i).dual Y.dual (.refl _) hY]

theorem stable (w : SignedPermutation m) (hX : Preserved X w)
    (hY : Y.blocks.Perm Y.dual.blocks) (hZ : Preserved Z w) :
    (assembly X a c hc Y Z roots).table.Stable w := by
  apply Assembly.stable
  · intro i j _
    exact pair_perm (signed X (w.act i)) (signed X (w.act j)).dual
      (signed X i) (signed X j).dual (hX i) ((hX j).map _)
  · intro i
    rw [residual X a c hc Y Z roots hY, residual X a c hc Y Z roots hY,
      pair_perm _ _ (signed X i) Y.dual (hX i) (.refl _), factor_perm _ _ (hZ i)]

end Complex

section Unitary

variable (a : ℝˣ) (c : NNReal) (hc : 0 < c) (Y : ComplexBlocks)
    (Z : Fin m → RealBlocks) (roots : Fin m → List (RankOneFields RootField))

/-- Complex tensor constituents induced to the reals. The second grades are real. -/
def unitaryAssembly : Assembly (constants a c hc) m where
  pair i j := TensorGrade.ofInduced a c hc archimedeanProduct
    ((unitarySigned X i).pair (unitarySigned X j).dual)
  block i := Maximal.ofUnitary a c hc archimedeanProduct (X i) Y (Z i) (roots i)
  field := .complex
  n₀ := Y.blocks.length
  dim _ := rfl
  base _ := rfl
  swap i j := by
    change ((unitarySigned X j).pair (unitarySigned X i).dual).factor =
      ((unitarySigned X i).pair (unitarySigned X j).dual).dual.factor
    rw [pair_dual, dual_dual, pair_comm]
  flip i j b e := by
    change ((unitarySigned X (i, !b)).pair (unitarySigned X (j, !e)).dual).factor =
      ((unitarySigned X (j, e)).pair (unitarySigned X (i, b)).dual).factor
    rw [unitarySigned_neg, unitarySigned_neg, dual_conjugate, dual_dual, pair_conjugate,
      pair_comm]

theorem unitaryResidual (hY : Y.conjugate.blocks.Perm Y.dual.blocks) (i : Index m) :
    (unitaryAssembly X a c hc Y Z roots).table.D i =
      ((unitarySigned X i).pair Y.dual).factor.value * (RealBlocks.signed Z i).factor.value := by
  rcases i with ⟨i, _ | _⟩
  · rfl
  · change ((X i).pair Y.dual).dual.factor.value * (Z i).dual.factor.value =
      ((X i).dual.conjugate.pair Y.dual).factor.value * (Z i).dual.factor.value
    rw [pair_dual, dual_dual, ← pair_conjugate (X i).dual Y,
      pair_perm _ _ (X i).dual.conjugate Y.dual (.refl _) hY]

theorem unitaryStable (w : SignedPermutation m) (hX : PreservedUnitary X w)
    (hY : Y.conjugate.blocks.Perm Y.dual.blocks) (hZ : RealBlocks.Preserved Z w) :
    (unitaryAssembly X a c hc Y Z roots).table.Stable w := by
  apply Assembly.stable
  · intro i j _
    exact pair_perm (unitarySigned X (w.act i)) (unitarySigned X (w.act j)).dual
      (unitarySigned X i) (unitarySigned X j).dual (hX i) ((hX j).map _)
  · intro i
    rw [unitaryResidual X a c hc Y Z roots hY, unitaryResidual X a c hc Y Z roots hY,
      pair_perm _ _ (unitarySigned X i) Y.dual (hX i) (.refl _), RealBlocks.factor_perm _ _ (hZ i)]

end Unitary
end ComplexBlocks
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
