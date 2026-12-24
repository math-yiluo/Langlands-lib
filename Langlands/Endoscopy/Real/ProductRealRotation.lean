import Langlands.Endoscopy.Real.ProductRealParityAction
import Langlands.Endoscopy.Real.RealEllipticTransport

/-! # Regular rotations in a complex elliptic chart -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology EllipticTransport EllipticPosition TorusCocycle
open EvenOrthogonal (Half full det)
open _root_.Matrix

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}
    (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    {t u : Coordinates s} {g : full m (complexUnit d)}

/-- The rotation in the complex orthogonal group in the frame's order of pairs. -/
def chartRotation (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (t : Coordinates s) :
    full m (complexUnit d) := E.rotate (t ∘ chamberOrder hn)

theorem traceCoord_injective (ht : denominator t ≠ 0) : Function.Injective (traceCoord ∘ t) :=
  Matrix.det_vandermonde_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2

theorem traceCoord_inv (u : ℂˣ) : traceCoord u⁻¹ = traceCoord u := by
  rw [traceCoord,traceCoord,inv_inv,add_comm]

local notation "I" => EvenOrthogonal.Index m
local notation "T" => fun a : Coordinates s => torus (a ∘ chamberOrder hn)

/-- A nonzero matrix entry of an intertwiner identifies the eigenvalues on the two axes. -/
theorem rotation_entry (hg : g * chartRotation hn E t = chartRotation hn E u * g)
    (i j : I) (hne : inChart E g j i ≠ 0) : T t i = T u j := by
  let v : EvenOrthogonal.Space m ℂ := Pi.single i 1
  have he : inChart E g *ᵥ (Matrix.diagonal (T t) *ᵥ v) =
      Matrix.diagonal (T u) *ᵥ (inChart E g *ᵥ v) := by
    have h := congrArg (fun r : full m (complexUnit d) =>
      coordinates E (r.val ((coordinates E).symm v))) hg
    change coordinates E (g.val ((E.rotate _).val ((coordinates E).symm v))) =
      coordinates E ((E.rotate _).val (g.val ((coordinates E).symm v))) at h
    have hv := EllipticTransport.rotate E (t ∘ chamberOrder hn) ((coordinates E).symm v)
    rw [LinearEquiv.apply_symm_apply] at hv
    rw [inChart_apply,inChart_apply,← hv,LinearEquiv.symm_apply_apply]
    rw [EllipticTransport.rotate] at h
    exact h
  have hv : Matrix.diagonal (T t) *ᵥ v = T t i • v := by
    funext k
    simp only [Matrix.mulVec_diagonal, v, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hk : k = i <;> simp [hk]
  rw [hv,Matrix.mulVec_smul,show v = Pi.single i 1 from rfl,Matrix.mulVec_single_one] at he
  have h := congrFun he j
  rw [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal] at h
  exact mul_right_cancel₀ hne h

/-- A conjugator determines a signed permutation by matching one eigenvalue per pair. -/
theorem move_of_rotation (ht : denominator t ≠ 0)
    (hg : g * chartRotation hn E t = chartRotation hn E u * g) :
    ∃ p : Move s, t = act p u := by
  have hs (i : Index s) : ∃ j : Index s, ∃ b : Bool,
      t i = if b then (u j)⁻¹ else u j := by
    obtain ⟨k,rfl⟩ := (chamberOrder hn).surjective i
    have h := inChart_isometry E g (.inl k) (.inr k)
    simp only [Sum.swap_inl, ↓reduceIte] at h
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    have he := rotation_entry hn E hg _ j (mul_ne_zero_iff.mp hj).1
    rcases j with l|l
    · exact ⟨chamberOrder hn l,false,Units.ext he⟩
    · exact ⟨chamberOrder hn l,true,Units.ext he⟩
  choose p b hp using hs
  have eq (i : Index s) : traceCoord (t i) = traceCoord (u (p i)) := by
    rw [hp]; split <;> simp [traceCoord_inv]
  have hinj : Function.Injective p := by
    intro i j hij
    apply traceCoord_injective ht
    simp only [Function.comp_apply,eq,hij]
  exact ⟨(Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), b), funext hp⟩

private theorem axes_injective (ht : denominator t ≠ 0) (ha : ∀ i, t i ≠ (t i)⁻¹) :
    Function.Injective (T t) := by
  have h : Function.Injective (t ∘ chamberOrder hn) := by
    intro i j hij
    exact (chamberOrder hn).injective (traceCoord_injective ht (congrArg traceCoord hij))
  have hne (i j : Half m) : t (chamberOrder hn i) ≠ (t (chamberOrder hn j))⁻¹ := by
    intro he
    have hij : chamberOrder hn i = chamberOrder hn j := traceCoord_injective ht (by
      simp only [Function.comp_apply,he,traceCoord_inv])
    rw [hij] at he
    exact ha _ he
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (h (Units.ext he))
  · exact (hne i j (Units.ext he)).elim
  · exact (hne j i (Units.ext he.symm)).elim
  · exact congrArg Sum.inr (h (inv_injective (Units.ext he)))

/-- If no axis has self-inverse eigenvalue, a regular rotation has no
orientation-reversing orthogonal centralizer element. -/
theorem rotation_centralizer_det (ht : denominator t ≠ 0) (ha : ∀ i, t i ≠ (t i)⁻¹)
    (hg : g * chartRotation hn E t = chartRotation hn E t * g) :
    det m (complexUnit d) g = 1 := by
  let c (i : I) := inChart E g i i
  have hd : inChart E g = Matrix.diagonal c := by
    ext i j
    rw [Matrix.diagonal_apply]
    split
    · subst j; rfl
    · rename_i hij
      by_contra h
      exact hij (axes_injective hn ht ha (rotation_entry hn E hg _ _ h).symm)
  have hpair (i : Half m) : c (.inl i) * c (.inr i) = 1 := by
    have h := inChart_isometry E g (.inl i) (.inr i)
    rw [hd] at h
    simpa [Matrix.diagonal_apply,ite_mul] using h
  apply Units.ext
  rw [← inChart_det E g,hd,Matrix.det_diagonal,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => hpair i

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
