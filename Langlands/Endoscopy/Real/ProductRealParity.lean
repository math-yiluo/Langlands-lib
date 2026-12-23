import Langlands.Endoscopy.Real.ProductRealBlocks
import Langlands.Endoscopy.Real.ProductRealPairMove

/-! # The determinant criterion for the oriented spectrum -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Parameter Weil.Archimedean CM TorusCocycle
open EvenOrthogonal (full det assemble assemble_bijective det_assemble det_eq_one_or_neg_one)

universe u
variable {s : Shape} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ ψ ξ : OrthogonalSection m χ}
  {f : EllipticLift m χ} {x : RealSum} {k : s.I → ℕ} {D : RealData.{u} s}

/-- A transporter between the standard orthogonal representations of two sections,
with prescribed determinant. -/
def IntertwinerSign (φ ψ : OrthogonalSection m χ) (a : ℂ) : Prop :=
  ∃ g : full m (1 : ℂˣ), (det m (1 : ℂˣ) g).val = a ∧ ∀ w, g * φ.toFull w = ψ.toFull w * g

theorem IntertwinerSign.iff_component (a : ℤˣ) :
    IntertwinerSign φ ψ ((a : ℤ) : ℂ) ↔ ∃ g, φ.Intertwines ψ g a := by
  have ht := ((orthogonalSection m χ).2 φ).2.1 ψ
  constructor
  · rintro ⟨g,hd,hg⟩
    obtain ⟨z,rfl⟩ := (assemble_bijective m (1 : ℂˣ)).surjective g
    have hz : z.right = a := by
      apply Units.ext
      apply Int.cast_injective (α := ℂ)
      rw [← det_assemble, hd]
    exact ⟨z.left,hz ▸ (ht z).mp hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,det_assemble ⟨g,a⟩,(ht ⟨g,a⟩).mpr hg⟩

theorem IntertwinerSign.transport (t : full m (1 : ℂˣ))
    (ht : ∀ w, t * ψ.toFull w = ξ.toFull w * t) :
    IntertwinerSign φ ξ 1 ↔ IntertwinerSign φ ψ (det m (1 : ℂˣ) t).val := by
  rcases det_eq_one_or_neg_one t with hd | hd <;> constructor
  all_goals rintro ⟨g,hg,h⟩
  case inl.mp | inr.mp =>
    refine ⟨t⁻¹ * g,?_,fun w => ?_⟩
    · simp [map_mul, map_inv, hg, hd]
    · have hi : t⁻¹ * ξ.toFull w = ψ.toFull w * t⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ht, mul_inv_cancel_right]
      rw [mul_assoc, h, ← mul_assoc, hi, mul_assoc]
  case inl.mpr | inr.mpr =>
    refine ⟨t * g,?_,fun w => ?_⟩
    · simp [map_mul, hg, hd]
    · rw [mul_assoc, h, ← mul_assoc, ht, mul_assoc]

namespace OrientedSpectrum

variable (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f)

theorem iff_sign (e : Index s → ℤ) :
    OrientedSpectrum φ e ↔ IntertwinerSign φ ((ofWeights e).composed hn hf) 1 := by
  rw [iff_factors hn hf, factors_iff_positive hn hf]
  simpa using (IntertwinerSign.iff_component (φ := φ) (ψ := (ofWeights e).composed hn hf) 1).symm

theorem reflected_iff_sign (e : Index s → ℤ) :
    OrientedSpectrum φ (outerExponent hn e) ↔
      IntertwinerSign φ ((ofWeights e).composed hn hf) (-1) := by
  rw [iff_factors hn hf, reflected_iff_negative hn hf]
  simpa using (IntertwinerSign.iff_component (φ := φ) (ψ := (ofWeights e).composed hn hf) (-1)).symm

/-- A move is allowed exactly when its sign occurs among the transporters to the ordered model. -/
theorem exponent_iff (C : Chamber s k) (u : Move s) :
    OrientedSpectrum φ (C.exponent u) ↔
      IntertwinerSign φ ((ofWeights C.ordered).composed hn hf) (flips u) := by
  rw [iff_sign hn hf, ← det_pairMove hn u]
  exact IntertwinerSign.transport _ (pairMove_intertwines hn hf C u)

variable {u v : Move s} {C : Chamber s k}

include hn hf in
theorem same_sign (huv : flips u = flips v) :
    OrientedSpectrum φ (C.exponent u) ↔ OrientedSpectrum φ (C.exponent v) := by
  rw [exponent_iff hn hf, exponent_iff hn hf, huv]

theorem opposite_sign (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (huv : flips u ≠ flips v) :
    OrientedSpectrum φ (C.exponent u) ∧ OrientedSpectrum φ (C.exponent v) ↔ φ.Stable := by
  obtain ⟨f,hf,_,_⟩ := realTorusLift m χ (h.sign_j hx)
  have hb := and_reflected h hx (C.ordered_spectrum hx)
  rw [iff_sign (h.degree hx) hf, reflected_iff_sign (h.degree hx) hf] at hb
  rw [exponent_iff (h.degree hx) hf, exponent_iff (h.degree hx) hf]
  have hs (w : Move s) : flips w = 1 ∨ flips w = -1 := by
    rw [← det_pairMove (h.degree hx)]
    exact det_eq_one_or_neg_one _
  rcases hs u with hu | hu <;> rcases hs v with hv | hv
  · exact (huv (hu.trans hv.symm)).elim
  · rwa [hu, hv]
  · rwa [hu, hv, and_comm]
  · exact (huv (hu.trans hv.symm)).elim

theorem iff_parity (hu : OrientedSpectrum φ (C.exponent u))
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (v : Move s) :
    OrientedSpectrum φ (C.exponent v) ↔ flips u = flips v ∨ φ.Stable := by
  by_cases huv : flips u = flips v
  · obtain ⟨f,hf,_,_⟩ := realTorusLift m χ (h.sign_j hx)
    exact iff_of_true ((same_sign (h.degree hx) hf huv).mp hu) (.inl huv)
  · simpa only [hu, true_and, huv, false_or] using opposite_sign (C := C) h hx huv

/-- For every chamber a single parity suffices, except that a zero coordinate
allows every move. The reference move may depend on the special class. -/
theorem parity_coset (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (C : Chamber s k) :
    ∃ u : Move s, ∀ v : Move s, OrientedSpectrum φ (C.exponent v) ↔
      flips u = flips v ∨ ∃ i, C.ordered i = 0 := by
  obtain ⟨e,he⟩ := exists_exponent h hx
  obtain ⟨u,rfl⟩ := (C.signedSpectrum_iff hx e).mp (he.signed h hx)
  refine ⟨u,fun v => ?_⟩
  rw [he.iff_parity h hx, h.stable_iff_zero hx (C.ordered_spectrum hx)]

end OrientedSpectrum
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
