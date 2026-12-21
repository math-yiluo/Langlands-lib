import Langlands.Endoscopy.Classical.TitsEvenFull
import Langlands.Endoscopy.Classical.TitsPinningProof
import Langlands.Endoscopy.Classical.EvenOrthogonalNonsplitIwasawaProof

/-! # The sign change on the trace-zero axis of the binary plane -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal.MatrixModel SelfDualBlocks
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u v

variable {m : ℕ} {F : Type u} [Field F] {K : Type v} [Field K]

theorem outside_swapLast (m : ℕ) : outside .even (swapLast (m + 1)) := by
  have h : (swapLast (m + 1)).flips = {Fin.last m} := by
    ext i
    simp [Signed.flips, swapLast, Fin.ext_iff]
  exact ⟨rfl, by rw [h, Finset.card_singleton]⟩

/-- The last sign change has trivial connected part, hence no additional pinned factors. -/
theorem matrix_swapLast (m : ℕ) (K : Type v) [Field K] :
    matrix .even K (swapLast (m + 1)) = componentMatrix K .even (swapLast (m + 1)) := by
  have h : connectedPart .even (swapLast (m + 1)) = Signed.identity (m + 1) := by
    rw [connectedPart, ite_eq_left (outside_swapLast m)]
    ext i <;> simp [Signed.comp, Signed.identity, swapLast]
  rw [Pinning.matrix_component, h, Pinning.matrix_id, one_mul]

/-- In the split matrix coordinates the component factor permutes just the middle pair. -/
theorem componentMatrix_swapLast (m : ℕ) (K : Type v) [Field K] :
    componentMatrix K .even (swapLast (m + 1)) = (swapMatrix m : GeneralLinear _ K).val := by
  ext i j
  simp only [componentMatrix, outside_swapLast, ↓reduceIte]
  change EvenOrthogonal.MatrixModel.Coord m at i j
  change (if (if j.val + 1 = m + 1 ∨ j.val = m + 1 then j.rev else j) = i then 1 else 0) =
    (swapMatrix m : GeneralLinear _ K).val i j
  have hs : (if j.val + 1 = m + 1 ∨ j.val = m + 1 then j.rev else j) =
      Equiv.swap (mid m) (mid' m) j := by
    by_cases h : j = mid m
    · simp [h, val_mid, rev_mid]
    by_cases h' : j = mid' m
    · simp [h', val_mid', rev_mid']
    rw [Equiv.swap_apply_of_ne_of_ne h h', ite_eq_right]
    exact fun h₁ => h₁.elim (fun e => ne_mid_iff.mp h (Nat.succ.inj e)) (ne_mid'_iff.mp h')
  rw [hs, swapMatrix, monomial_apply]
  simp [eq_comm]

/-- The reflection on rational coordinates interchanges the two isotropic coordinates. -/
theorem epsilonMatrix_mul_wingBasis [NeZero (2 : K)] (m : ℕ) (r : K) (hr : r ≠ 0) :
    epsilonMatrix m * (wingBasis m r hr).val =
      (wingBasis m r hr).val * (swapMatrix m : GeneralLinear _ K).val := by
  apply Matrix.mulVec_injective
  funext v i
  have hw (x) : (wingBasis m r hr).val *ᵥ x = wingMap m r x :=
    LinearMap.toMatrix'_mulVec _ _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, hw, epsilonMatrix,
    Matrix.mulVec_diagonal, wingMap_apply, wingMap_apply, swapMatrix]
  simp only [monomial_mulVec_apply, Equiv.symm_swap, Pi.one_apply,
    Units.val_one, one_mul, Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases h : i = mid m
  · simp [h, mid_ne_mid', add_comm]
  by_cases h' : i = mid' m
  · simp [h', (mid_ne_mid' m).symm, ← neg_div]
  simp [h, h', Equiv.swap_apply_of_ne_of_ne]

theorem epsilonMatrix_map [Algebra F K] (m : ℕ) :
    (epsilonMatrix m).map (algebraMap F K) = epsilonMatrix m := by
  rw [epsilonMatrix, Matrix.diagonal_map (map_zero _), epsilonMatrix]
  congr 1
  funext i
  split <;> simp

theorem epsilonMatrix_sq (m : ℕ) :
    epsilonMatrix (F := F) m * epsilonMatrix m = 1 := by
  rw [epsilonMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split <;> simp

private theorem planeSign_eq_epsilonMatrix (m : ℕ) :
    (monomial (Equiv.refl _) (planeSign m) : GeneralLinear _ F).val = epsilonMatrix m := by
  ext i j
  rw [monomial_apply, Equiv.refl_apply, epsilonMatrix, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst i
    simp [planeSign, apply_ite Units.val]
  · rw [ite_eq_right h, ite_eq_right h]

/-- For the flags with extended Levi the diagonal sign change is already in block coordinates. -/
theorem mem_fullM_of_epsilonMatrix [NeZero (2 : F)] {d : Fˣ} (s : EvenOrthogonal.StandardFlag m d)
    (hs : s.wing = none ∨ s.cuts.last = m) {g : fullPoints m d}
    (hg : g.val.val = epsilonMatrix m) : g ∈ fullM s := by
  have hw : (stableFlag s).wing = none := by
    unfold stableFlag
    split
    · rfl
    · exact hs.resolve_right ‹_›
  have hb : basis (stableFlag s) = 1 := by simp [basis, hw]
  rw [fullM, Subgroup.mem_comap, Aubert.General.mem_conjugateSubgroup, hb, inv_one,
    one_mul, mul_one, Subgroup.coe_subtype, mem_leviSubgroup_iff F (SplitBC.cutLabel_monotone _)]
  intro i j hij
  rw [hg, epsilonMatrix, Matrix.diagonal_apply_ne _ (fun h => hij (congrArg _ h))]

/-- The reflection of AGIKMS §1.2 in the rational and split models of the full group. -/
theorem epsilon : EpsilonStatement.{u, v} := by
  intro p _ F m d
  let ε : fullPoints m d := ⟨_, planeSign_mem_ofForm d⟩
  have he : ε.val.val = epsilonMatrix m := planeSign_eq_epsilonMatrix m
  refine ⟨ε, he, ?_, ?_, fun s hs => mem_fullM_of_epsilonMatrix s hs he, ?_⟩
  · intro h
    have hdet : ε.val.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp h.2)
    have hn : ε.val.val.det = -1 := det_planeSign
    rw [hn] at hdet
    exact two_ne_zero (show (2 : F.Carrier) = 0 by
      rw [← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp hdet)
  · rw [pow_two]
    apply Subtype.ext
    apply Units.ext
    change ε.val.val * ε.val.val = 1
    rw [he, epsilonMatrix_sq]
  · intro K _ _ _ r hr
    rw [matrix_swapLast, and_self, componentMatrix_swapLast]
    let B := splitting m d r hr
    change (B⁻¹).val * ε.val.val.map (algebraMap F.Carrier K) * B.val = _
    have hB : epsilonMatrix m * B.val = B.val * (swapMatrix m : GeneralLinear _ K).val :=
      epsilonMatrix_mul_wingBasis m r (root_ne_zero hr)
    rw [he, epsilonMatrix_map, mul_assoc, hB, ← mul_assoc, B.inv_mul, one_mul]

end Langlands.Endoscopy.ClassicalTits.Even
