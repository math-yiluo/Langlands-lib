import Langlands.Endoscopy.Real.RealTorusCentralizerStatement
import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerProof

/-! # The full centralizer from the signs of an elliptic torus -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean

private theorem signs_bijective {m n : ℕ} {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection m χ)
    (D : OrthogonalBlocks φ.toFull (Fin n)) (hD : D.HasRealLines)
    (c : PairSigns m × ℤˣ →* fullParameterCentralizer φ.toFull) (hc : Function.Injective c) :
    Function.Bijective c := by
  obtain ⟨_, _, _, _, _, _, hn⟩ := hD
  obtain ⟨_, _, hfin, _, _, _, e, _⟩ := orthogonalBlockCentralizer φ.toFull D
  refine (Nat.bijective_iff_injective_and_card c).mpr ⟨hc, ?_⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_units_int, ZMod.card, hn, Fintype.card_option, Fintype.card_fin, pow_succ 2 (m + 1)]

/-- The factored torus signs and the outer sign give the entire orthogonal
centralizer, with the outer sign as its component projection. -/
theorem realTorusCentralizer : RealTorusCentralizerStatement := by
  intro m n χ φ D hD f hf hi he k g hg
  let ψ := hf.sectionOf k
  have hstd (w : RealWeil) : g.val * φ.toFull w = ψ.toFull w * g.val := by
    have h := congrArg (standard m χ) (hg w)
    have hg₀ : standard m χ (SemidirectProduct.inl g) = g.val := by
      change g.val * component m (1 : ℂˣ) (χ 1) = g.val
      rw [map_one, map_one, mul_one]
    rw [map_mul, map_mul, hg₀] at h
    exact h
  let a := (assemble m (1 : ℂˣ)).comp (hf.signExtension he)
  let b := (MulAut.conj g.val⁻¹).toMonoidHom.comp a
  have hb (s) : g.val * b s = a s * g.val := by
    change g.val * (g.val⁻¹ * a s * (g.val⁻¹)⁻¹) = _
    rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]
  have hmem (s) : b s ∈ fullParameterCentralizer φ.toFull := by
    have ha : a s ∈ fullParameterCentralizer ψ.toFull := hf.signExtension_mem hi he k s
    rw [fullParameterCentralizer, Subgroup.mem_centralizer_iff, Set.forall_mem_range] at ha ⊢
    intro w
    apply mul_left_cancel (a := g.val)
    rw [← mul_assoc, hstd, mul_assoc, hb, ← mul_assoc, ha, mul_assoc, ← hstd,
      ← mul_assoc, ← hb, mul_assoc]
  let c := b.codRestrict (fullParameterCentralizer φ.toFull) hmem
  have hc : Function.Injective c := by
    intro s t h
    have h' : b s = b t := congrArg Subtype.val h
    exact hf.signExtension_injective hi he ((assemble_bijective m (1 : ℂˣ)).injective
      ((MulAut.conj g.val⁻¹).injective h'))
  refine ⟨MulEquiv.ofBijective c (signs_bijective φ D hD c hc), fun s => ⟨hb s, ?_⟩⟩
  have hd := congrArg (det m (1 : ℂˣ)) (hb s)
  rw [map_mul, map_mul, show det m (1 : ℂˣ) g.val = 1 from g.property, one_mul, mul_one] at hd
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  change ((parameterComponent φ.toFull (c s) : ℤ) : ℂ) = _
  rw [← (evenParameterCentralizer φ.toFull).1]
  exact (congrArg Units.val hd).trans (det_assemble (hf.signExtension he s))

end Langlands.Endoscopy.Real
