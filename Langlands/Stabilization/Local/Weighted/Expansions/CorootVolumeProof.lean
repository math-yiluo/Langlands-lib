import Langlands.Stabilization.Local.Weighted.Expansions.CorootVolume
import Langlands.LinearAlgebra.GMFamilyDescentVolume
import Langlands.LinearAlgebra.GMFamilyGramCoordinates

/-! # Signed Gram volumes under coroot projection

Proof of `CorootVolumeStatement`: the signed volume formula II.3.10(3) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
p. 297, the orthogonal projection of a normalized coroot onto the space of a
restricted character, and the volume identity `m m'_β = d_R^G(M, L_β) m_β`
on p. 298. -/

noncomputable section
open Classical Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I K : Type}

/-- `|t| · sign t = t`, including `t = 0`. -/
private lemma abs_sign (t : ℝ) : |t| * Real.sign t = t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h, mul_neg_one, neg_neg]
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, mul_one]

/-- `rootVolume` is the Gram volume of the family indexed by the finite set. -/
lemma rootVolume_eq_gram (c : (I → ℤ) → E) (B : Finset (I → ℤ)) :
    rootVolume c B = gramVolume (fun α : B => c α) := by
  rw [gramVolume_eq_sqrt_det]
  rfl

/-- Equation (3) of II.3.10: if each `ρ α` is a real multiple, possibly zero or
negative, of a vector `c α` with `χ α (c α) = 1`, the signed volume of `ρ` is the
volume of `c` times the product of the evaluations `χ α (ρ α)`. -/
lemma basisWeight_coroot (χ : (I → ℤ) → Module.Dual ℝ E) (c ρ : (I → ℤ) → E)
    (B : Finset (I → ℤ)) (hc : ∀ α ∈ B, χ α (c α) = 1)
    (hρ : ∀ α ∈ B, ∃ t : ℝ, ρ α = t • c α) :
    basisWeight χ ρ B = rootVolume c B * ∏ α ∈ B, χ α (ρ α) := by
  let t := fun α => χ α (ρ α)
  have he : (fun α : B => ρ α) = fun α : B =>
      ∑ β : B, Matrix.diagonal (fun i : B => t i) β α • c β := by
    funext α
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    obtain ⟨s, hs⟩ := hρ α α.property
    simp [t, hs, hc α α.property]
  have hv : rootVolume ρ B = |∏ α ∈ B, t α| * rootVolume c B := by
    rw [rootVolume_eq_gram, rootVolume_eq_gram, he, gramVolume_transform, Matrix.det_diagonal,
      Finset.prod_coe_sort]
  rw [basisWeight, hv, mul_comm _ (rootVolume c B), mul_assoc, Finset.abs_prod,
    ← Finset.prod_mul_distrib]
  exact congrArg (rootVolume c B * ·) (Finset.prod_congr rfl fun α _ => abs_sign (t α))

variable [FiniteDimensional ℝ E]

/-- If `ψ` agrees with `χ` on `U` and the normalized coroot `c` of `χ` lies in `U`,
then `χ b > 0` for the normalized coroot `b` of `ψ`, and the orthogonal projection
of `b` onto `U` is `χ b • c`. -/
lemma IsNormalizedCoroot.project {U : Submodule ℝ E} {χ ψ : Module.Dual ℝ E} {c b : E}
    (hc : IsNormalizedCoroot χ c) (hb : IsNormalizedCoroot ψ b) (hm : c ∈ U)
    (hr : ∀ x ∈ U, ψ x = χ x) : 0 < χ b ∧ U.starProjection b = χ b • c := by
  have he : ‖c‖ ^ 2 * χ b = ‖b‖ ^ 2 := by
    rw [← hc.2, real_inner_comm, hb.2, hr c hm, hc.1, mul_one]
  constructor
  · have hne : b ≠ 0 := by
      intro h
      simpa [h] using hb.1
    exact pos_of_mul_pos_right (he.symm ▸ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne) : 0 < ‖b‖ ^ 2))
      (sq_nonneg ‖c‖)
  · apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (U.smul_mem _ hm)
    intro x hx
    rw [inner_sub_left, real_inner_smul_left, hb.2, hc.2, hr x hx, ← he]
    ring

omit [FiniteDimensional ℝ E] in
/-- Reindexing a root volume along an injective restriction of roots. -/
private lemma rootVolume_image (res : (K → ℤ) → I → ℤ) (B : Finset (K → ℤ))
    (c : (I → ℤ) → E) (hi : Set.InjOn res B) :
    rootVolume c (B.image res) = gramVolume (fun β : B => c (res β)) := by
  let e : B ≃ ↥(B.image res) := Equiv.ofBijective
    (fun β : B => ⟨res β, Finset.mem_image_of_mem res β.property⟩) (by
      constructor
      · intro x y h
        exact Subtype.ext (hi x.property y.property (congrArg Subtype.val h))
      · rintro ⟨α, hα⟩
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
        exact ⟨⟨β, hβ⟩, rfl⟩)
  rw [rootVolume_eq_gram]
  exact (gramVolume_reindex e (fun α : ↥(B.image res) => c α)).symm

/-- The three identities of `CorootVolumeStatement`. -/
theorem corootVolume : CorootVolumeStatement.{u} := by
  intro E _ _ _
  refine ⟨fun _ => basisWeight_coroot, fun _ _ _ _ _ hc => hc.project, ?_⟩
  intro I K res B χ ψ c b aG aR aM aL hGM hMR hGL hd hi hv hc hb hm hr
  obtain ⟨v, hv⟩ := hv
  let t := fun β => χ (res β) (b β)
  let U := (aM ⊓ aGᗮ : Submodule ℝ E)
  have hp : ∀ β : B, 0 < t β ∧ U.starProjection (b β) = t β • c (res β) :=
    fun β => (hc β β.property).project (hb β β.property) (hm β β.property) (hr β β.property)
  have he : (fun i => ((descentProjection aM aG aR aL (v i)) : E)) =
      fun i => t i.val • c (res i.val) := by
    funext i
    change U.starProjection (v i : E) = _
    rw [hv, (hp i).2]
  have hvol := dDescent_mul_gramVolume hGM hMR hGL hd v
  rw [← gramVolume_subtype _ (fun i => descentProjection aM aG aR aL (v i)), he,
    gramVolume_smul (fun β : B => c (res β)) (fun β : B => t β) (fun β => (hp β).1),
    Finset.prod_coe_sort, ← rootVolume_image res B c hi, mul_comm (∏ β ∈ B, t β)] at hvol
  simp only [hv] at hvol
  rw [rootVolume_eq_gram b]
  exact hvol.symm

end Langlands.Stabilization.Local.Weighted.Expansions
