import Langlands.Endoscopy.Cover.MatrixCorrection

/-! # Conjugation by the corrected matrix section -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.Topology Generic Parameter Multiplicative

namespace MatrixCorrection

section Extension

variable {W H E : Type*} [Group W] [Group H] [Group E] {S : GroupExtension H E W}

private theorem trivial_action (S : GroupExtension H E W) {z : H}
    (hz : z ∈ Subgroup.center H) : S.conjAct (S.inl z) = 1 := by
  apply MulEquiv.ext
  intro a
  apply S.inl_injective
  rw [S.inl_conjAct_comm, ← map_mul, ← Subgroup.mem_center_iff.mp hz, map_mul, mul_inv_cancel_right]
  rfl

private theorem action_exists (s : S.Section)
    (hc : ∀ w v, ∃ z ∈ Subgroup.center H, s w * s v = S.inl z * s (w*v)) :
    ∃ θ : W →* MulAut H, ∀ w, S.conjAct (s w) = θ w := by
  refine ⟨MonoidHom.mk' (fun w => S.conjAct (s w)) ?_, fun _ => rfl⟩
  intro w v
  obtain ⟨z, hz, e⟩ := hc w v
  rw [← map_mul S.conjAct, e, map_mul S.conjAct, trivial_action S hz, one_mul]

private theorem cont_action [TopologicalSpace W] [TopologicalSpace H] [TopologicalSpace E]
    [IsTopologicalGroup E] (hi : IsEmbedding S.inl) {s : S.Section} (hs : Continuous s)
    {θ : W →* MulAut H} (hθ : ∀ w, S.conjAct (s w) = θ w) :
    Continuous (fun a : W × H => θ a.1 a.2) := by
  apply hi.continuous_iff.mpr
  have h : S.inl ∘ (fun a : W × H => θ a.1 a.2) =
      fun a => s a.1 * S.inl a.2 * (s a.1)⁻¹ := by
    funext a
    rw [Function.comp_apply, ← hθ, S.inl_conjAct_comm]
  rw [h]
  exact ((hs.comp continuous_fst).mul (hi.continuous.comp continuous_snd)).mul
    (hs.comp continuous_fst).inv

end Extension

universe u

variable {W Y N I : Type u} [Group W] [AddCommGroup Y] [AddCommGroup N]
  {ρ : Representation ℤ W Y} {τ : Representation ℤ W N} {f : τ.IntertwiningMap ρ}
  {B : MatrixLGroup W} {j : DualPoints Y →* ComplexGL B.n} {m : W → ComplexGL B.n}
  (hj : ∀ a, j a ∈ B.dual) (hm : ∀ w, (m w, w) ∈ B.group)
  {e : Module.Basis I ℤ N} {π : W →* Equiv.Perm I} {U : I → ℂ → ComplexGL B.n}
  {l k : W → DualPoints Y}

private theorem inl_embedding [TopologicalSpace W] : IsEmbedding (matrixRow B hm).inl := by
  apply (show IsEmbedding (Subtype.val : B.group → _) from .subtypeVal).of_comp_iff.mp
  exact (isEmbedding_prodMkLeft (1 : W)).comp (.subtypeVal (p := fun h => h ∈ B.dual))

private theorem cont_section [TopologicalSpace W] (h : IsLocallyConstant m)
    (hl : IsLocallyConstant l) : Continuous (matrixSection B hj hm l) := by
  exact (((hl.comp j).continuous.inv.mul h.continuous).prodMk continuous_id).subtype_mk _

private theorem ratio (l k : W → DualPoints Y) (w : W) :
    matrixSection B hj hm l w = (matrixRow B hm).inl (matrixTorus B hj ((l w)⁻¹ * k w)) *
      matrixSection B hj hm k w := by
  apply Subtype.ext
  apply Prod.ext
  · change (j (l w))⁻¹ * m w = j ((l w)⁻¹ * k w) * ((j (k w))⁻¹ * m w)
    rw [map_mul j, map_inv j, ← mul_assoc, mul_inv_cancel_right]
  · exact (one_mul w).symm

private theorem torus_action
    (ha : ∀ w a, m w * j a * (m w)⁻¹ = j (dualAct ρ w a))
    (l : W → DualPoints Y) (w : W) (a : DualPoints Y) :
    (matrixRow B hm).conjAct (matrixSection B hj hm l w) (matrixTorus B hj a) =
      matrixTorus B hj (dualAct ρ w a) := by
  apply (matrixRow B hm).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  apply Subtype.ext
  apply Prod.ext
  · change (j (l w))⁻¹ * m w * j a * ((j (l w))⁻¹ * m w)⁻¹ = j (dualAct ρ w a)
    rw [mul_inv_rev, inv_inv, mul_assoc _ (m w), ← mul_assoc _ (m w)⁻¹,
      mul_assoc _ (m w * j a), ha, ← map_inv j, ← map_mul j, mul_comm (l w)⁻¹,
      map_mul j, map_inv j, mul_assoc, inv_mul_cancel, mul_one]
  · exact (show w * 1 * w⁻¹ = 1 by simp)

variable [TopologicalSpace W] {p : HyperCocycle f}

private theorem reorder {A : Type*} [CommGroup A] (a b z c : A) :
    a⁻¹ * (b⁻¹ * z) = z * c * (a * b)⁻¹ * c⁻¹ := by
  rw [mul_inv_rev, mul_assoc z c, mul_comm c, ← mul_assoc z, mul_inv_cancel_right]
  ac_rfl

private theorem factor_formula (hp : IsEndoscopicLabel f e π j m U p)
    (ha : ∀ w a, m w * j a * (m w)⁻¹ = j (dualAct ρ w a))
    (l : W → DualPoints Y) (w v : W) :
    matrixSection B hj hm l w * matrixSection B hj hm l v =
      (matrixRow B hm).inl (matrixTorus B hj (correctedFactor ρ (HyperCocycle.fst f p) l w v)) *
        matrixSection B hj hm l (w*v) := by
  apply Subtype.ext
  apply Prod.ext
  · change (j (l w))⁻¹ * m w * ((j (l v))⁻¹ * m v) =
      j (correctedFactor ρ (HyperCocycle.fst f p) l w v) * ((j (l (w*v)))⁻¹ * m (w*v))
    have h : m w * (j (l v))⁻¹ = (j (dualAct ρ w (l v)))⁻¹ * m w := by
      rw [← ha, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    rw [mul_assoc _ (m w), ← mul_assoc (m w), h, mul_assoc _ (m w), hp.1]
    simp only [← mul_assoc, ← map_inv j, ← map_mul j, correctedFactor]
    congr 2
    exact reorder _ _ _ _
  · exact (one_mul (w*v)).symm

private theorem factor_kernel (hl : ∀ w, adjointMap f (l w) = HyperCocycle.snd f p w) (w v : W) :
    adjointMap f (correctedFactor ρ (HyperCocycle.fst f p) l w v) = 1 := by
  have eqv : adjointMap f (dualAct ρ w (l v)) = dualAct τ w (adjointMap f (l v)) := by
    apply MonoidHom.ext
    intro n
    change l v (ofAdd (ρ w⁻¹ (f n.toAdd))) = l v (ofAdd (f (τ w⁻¹ n.toAdd)))
    rw [f.isIntertwining]
  rw [correctedFactor, map_mul, map_mul, map_inv (adjointMap f), map_mul, eqv, hl, hl, hl,
    (HyperCocycle.isPair f p).2, mul_comm (HyperCocycle.snd f p (w*v))]
  exact mul_inv_cancel _

private theorem roots (hp : IsEndoscopicLabel f e π j m U p)
    (hu : ∀ a i r, j a * U i r * (j a)⁻¹ = U i ((a (ofAdd (f (e i))) : ℂ) * r))
    (hl : ∀ w, adjointMap f (l w) = HyperCocycle.snd f p w) :
    RootMultiplier U π (fun w => (j (l w))⁻¹ * m w) 1 := by
  intro w i r
  have h : m w * U ((π w)⁻¹ i) r * (m w)⁻¹ = j (l w) * U i r * (j (l w))⁻¹ := by
    rw [hp.2, hu]
    dsimp only
    rw [← hl]
    rfl
  change (j (l w))⁻¹ * m w * U ((π w)⁻¹ i) r * ((j (l w))⁻¹ * m w)⁻¹ = U i ((1 : ℂ)*r)
  rw [one_mul, mul_inv_rev, inv_inv, mul_assoc _ (m w), ← mul_assoc _ (m w)⁻¹,
    mul_assoc _ (m w * _), h, ← mul_assoc (j (l w))⁻¹, inv_mul_cancel_left,
    inv_mul_cancel_right]

end MatrixCorrection

open MatrixCorrection

/-- All lifts of the adjoint component of the matrix label induce the same
pinned action. Their factor sets are the corrected torus defects. -/
theorem matrixCorrection : MatrixCorrectionStatement := by
  intro W Y N I _ _ _ _ _ ρ τ f e π B j m U p hj hm J S hp h ha hu hz hex
  obtain ⟨l, hl, hl'⟩ := hex
  have hi : IsEmbedding S.inl := inl_embedding hm
  refine ⟨hi, continuous_snd.comp continuous_subtype_val, ?_⟩
  obtain ⟨θ, hθ⟩ := action_exists (matrixSection B hj hm l) (fun w v =>
    ⟨_, hz _ (factor_kernel hl' w v), factor_formula hj hm hp ha l w v⟩)
  refine ⟨θ, ⟨cont_action hi (cont_section hj hm h hl) hθ, ?_, ?_⟩, ?_⟩
  · intro w a
    rw [← hθ]
    exact torus_action hj hm ha l w a
  · intro k hk hk' s
    refine ⟨cont_section hj hm h hk, ?_, roots hp hu hk', factor_formula hj hm hp ha k⟩
    intro w
    have hz' := hz ((k w)⁻¹ * l w) (by rw [map_mul, map_inv (adjointMap f), hk', hl', inv_mul_cancel])
    change S.conjAct (matrixSection B hj hm k w) = θ w
    rw [ratio hj hm k l w, map_mul S.conjAct, trivial_action S hz', one_mul]
    exact hθ w
  · intro θ' hθ'
    exact MonoidHom.ext fun w => ((hθ'.2.2 l hl hl').2.1 w).symm.trans (hθ w)

end Langlands.Endoscopy.Cover
