import Langlands.Endoscopy.Real.ProductRealRotationTraceNonvanishing
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Ordinary regularity of the square of a twisted rotation -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EllipticPlanes EllipticCohomology
open EvenOrthogonal (Half)

variable {m : ℕ} {u : CompactElliptic m}

/-- The ordinary coordinates, after squaring, still give simple twisted spectrum. -/
def squareSimpleCoordinates (m : ℕ) : Set (CompactElliptic m) :=
  {u | u ^ 2 ∈ simpleCoordinates m}

theorem isOpen_squareSimpleCoordinates (m : ℕ) : IsOpen (squareSimpleCoordinates m) :=
  (isOpen_simpleCoordinates m).preimage (continuous_id.pow 2)

theorem dense_squareSimpleCoordinates (m : ℕ) : Dense (squareSimpleCoordinates m) := by
  let f : CompactElliptic m →* CompactElliptic m := powMonoidHom 2
  have hf : Function.Surjective f := by
    intro v
    choose a ha using fun i => Circle.exp_surjective (v i)
    refine ⟨fun i => Circle.exp (a i / 2), ?_⟩
    funext i
    change Circle.exp (a i / 2) ^ 2 = v i
    rw [sq, ← Circle.exp_add, add_halves, ha]
  exact (dense_simpleCoordinates m).preimage (f.isOpenMap_of_sigmaCompact hf (continuous_id.pow 2))

theorem dense_nonzeroCoordinates_square {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (t y : PairSigns m) (h₁ : y none = t none) (h₂ : positivePlanes y = positivePlanes t) :
    Dense (nonzeroCoordinates t (stableWeight k - torusRho m) y ∩ squareSimpleCoordinates m) :=
  ((dense_nonzeroCoordinates_iff ha hp t y).mpr ⟨h₁,h₂⟩).inter_of_isOpen_left
    (dense_squareSimpleCoordinates m) (isOpen_nonzeroCoordinates _ _ _)

private theorem eq_or_inv_of_traceCoord {a b : ℂˣ} (h : traceCoord a = traceCoord b) :
    a = b ∨ a = b⁻¹ := by
  have h' := (pair a b).trans (sub_eq_zero.mpr h)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left a.ne_zero) with h₁ | h₂
  · exact Or.inl (inv_mul_eq_one.mp (Units.ext (sub_eq_zero.mp h₁).symm))
  · exact Or.inr (eq_inv_of_mul_eq_one_left (inv_eq_one.mp (Units.ext (sub_eq_zero.mp h₂).symm)))

/-- The distinguished coordinate of the square is one. Its trace separates it from all
ordinary coordinates, whose own traces are pairwise distinct. -/
theorem injective_traceCoord_twistedSquare (hu : u ∈ squareSimpleCoordinates m) :
    Function.Injective (traceCoord ∘ includeCircle m (u * compactReflection m u)) := by
  change Function.Injective (eigenvalues (includeCircle m (u ^ 2))) at hu
  let a := includeCircle m (u * compactReflection m u)
  have hn : a none = 1 := by
    change Circle.toUnits (u none * (u none)⁻¹) = 1
    rw [mul_inv_cancel,map_one]
  have he (i : Half m) : (a i).val = eigenvalues (includeCircle m (u ^ 2)) (.inl i) := by
    cases i with
    | none => rw [hn]; rfl
    | some i => rw [sq]; rfl
  have hi : Function.Injective a := by
    intro i j h
    exact Sum.inl.inj (hu ((he i).symm.trans ((congrArg Units.val h).trans (he j))))
  intro i j h
  rcases eq_or_inv_of_traceCoord h with h' | h'
  · exact hi h'
  change a i = (a j)⁻¹ at h'
  cases j with
  | none => rw [hn,inv_one,← hn] at h'; exact hi h'
  | some j =>
    have hj : ((a (some j))⁻¹).val = eigenvalues (includeCircle m (u ^ 2)) (.inr (some j)) := by
      rw [sq]; rfl
    exact False.elim (Sum.inl_ne_inr (hu ((he i).symm.trans ((congrArg Units.val h').trans hj))))

theorem denominator_twistedSquare {s : Shape} (hn : s.NO = 2 * (m + 1))
    (p : Index s ≃ Half m) (hu : u ∈ squareSimpleCoordinates m) :
    denominator (coords ((u * compactReflection m u) ∘ p : Torus s)) ≠ 0 := by
  have h : s.NO % 2 = 0 := by omega
  unfold denominator
  rw [h]
  refine mul_ne_zero (by simp) (Matrix.det_vandermonde_ne_zero_iff.mpr ?_)
  exact (injective_traceCoord_twistedSquare hu).comp p.injective

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
