import Langlands.Endoscopy.Cover.QuadraticAuxiliaryCharacter

/-! # Dual conjugacy of elliptic auxiliary embeddings -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 Data.SL2EllipticTorus Langlands.GroupTheory
open scoped Classical
attribute [local instance] auxiliaryTopology

section General

variable {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (U : Subgroup W) (hU : U.index = 2)
  {r r' : W → ℂˣ × ℂˣ} (hr : IsAuxiliaryCocycle U hU r) (hr' : IsAuxiliaryCocycle U hU r')
  (ho : IsOpen (U : Set W))
local notation "A" => inducedAction U hU
local notation "n" => weylHom U hU
local notation "H" => endoscopicGroup U hU
local notation "B" => AuxiliaryLGroup U hU

/-- Conjugation is tested on the pinning section of the whole matrix extension. -/
theorem auxiliaryEmbedding_conjugate_iff (p : ℂˣ × ℂˣ) :
    (∀ g : H, auxiliaryEmbedding U hU hr' ho g = SemidirectProduct.inl p *
      auxiliaryEmbedding U hU hr ho g * (SemidirectProduct.inl p)⁻¹) ↔
    ∀ w, r' w * A w p = p * r w := by
  have hj := auxiliaryEmbedding_spec U hU hr ho
  have hj' := auxiliaryEmbedding_spec U hU hr' ho
  constructor
  · intro h w
    let g : H := ⟨(n w, w), 1, by simp⟩
    have hg : g.val.1 = torus 1 * n g.val.2 := by rw [map_one, one_mul]
    have he := eq_mul_inv_iff_mul_eq.mp (h g)
    rw [hj'.2 g 1 hg, hj.2 g 1 hg, map_one, one_mul, one_mul] at he
    have hf := congrArg (fun x : B => x.left) he
    change r' w * A w p = p * A 1 (r w) at hf
    simpa only [map_one, MulAut.one_apply] using hf
  · intro h g
    obtain ⟨z,hz⟩ := g.property
    have hg : g.val.1 = torus z * n g.val.2 := by rw [hz, inv_mul_cancel_right]
    rw [eq_mul_inv_iff_mul_eq, hj'.2 g z hg, hj.2 g z hg]
    apply SemidirectProduct.ext
    · change dualHilbert z * r' g.val.2 * A g.val.2 p = p * A 1 (dualHilbert z * r g.val.2)
      rw [map_one, MulAut.one_apply, mul_assoc, h, mul_left_comm]
    · exact (mul_one _).trans (one_mul _).symm

end General

attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_moduleTopology
  extension_ring extension_t2 relative_topologicalGroup torus_isTopologicalGroup
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] {d : F} {u : Fˣ}
  {r r' : Relative d u → ℂˣ × ℂˣ}
  (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)
  (hr' : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r')
local notation "U" => MonoidHom.ker (parity d u)
local notation "i" => parity_index d u
local notation "J" => flipLift d u
local notation "H" => endoscopicGroup U i
local notation "j" => auxiliaryEmbedding U i

/-- The ratio of coordinates of the conjugator is forced by the odd lift. -/
theorem relativeAuxiliary_conjugate_iff (p : ℂˣ × ℂˣ) :
    (∀ g : H, j hr' (parity_open d u) g = SemidirectProduct.inl p *
      j hr (parity_open d u) g * (SemidirectProduct.inl p)⁻¹) ↔
    auxiliaryCharacter hr' = auxiliaryCharacter hr ∧ (r' J).1 = p.1 / p.2 * (r J).1 := by
  rw [auxiliaryEmbedding_conjugate_iff]
  constructor
  · intro h
    constructor
    · apply ContinuousMonoidHom.ext
      intro y
      have hy := h (unitLift d u y)
      rw [show inducedAction U i (unitLift d u y) p = p by simp [inducedAction], mul_comm p] at hy
      exact congrArg Prod.fst (mul_right_cancel hy)
    · have hj := h J
      rw [show inducedAction U i J p = p.swap by simp [inducedAction]] at hj
      rw [div_mul_eq_mul_div, div_eq_mul_inv, eq_mul_inv_iff_mul_eq]
      exact congrArg Prod.fst hj
  · rintro ⟨hη,hb⟩ w
    have h1 := congrFun (inducedTwistAt_character hr') w
    have h2 := congrFun (inducedTwistAt_character hr) w
    rw [hη, hb] at h1
    rw [← h1, ← h2]
    have hm : w ∈ U ↔ w.right = 1 := Iff.rfl
    by_cases hw : w.right = 1
    · simp [inducedTwistAt, inducedAction, hw, mul_comm]
    · simp only [inducedTwistAt, ite_eq_right hw, inducedAction, MonoidHom.coe_mk,
        OneHom.coe_mk, ite_eq_right (mt hm.mp hw), map_mul]
      have he : dualHilbert (p.1 / p.2) * p.swap = p := by
        apply Prod.ext
        · exact div_mul_cancel _ _
        · change (p.1 / p.2)⁻¹ * p.1 = p.2
          rw [inv_div, div_mul_cancel]
      change _ * (_ * _) * p.swap = _
      rw [mul_comm (dualHilbert (p.1 / p.2)), mul_assoc _ _ p.swap, mul_assoc _ _ p.swap, he]
      ac_rfl

variable [ProperSpace F] [CharZero F] [Fact (¬ IsSquare d)] (hl : LocalClasses d)

/-- Two embeddings have the same comparing character precisely when they are
conjugate by the dual of the induced torus. -/
theorem weilMu_eq_iff_conjugate :
    weilMu hl hr' = weilMu hl hr ↔ ∃ p : ℂˣ × ℂˣ, ∀ g : H,
      j hr' (parity_open d u) g = SemidirectProduct.inl p *
        j hr (parity_open d u) g * (SemidirectProduct.inl p)⁻¹ := by
  rw [weilMu_eq_iff]
  constructor
  · intro he
    refine ⟨((r' J).1 / (r J).1, 1), (relativeAuxiliary_conjugate_iff hr hr' _).mpr ⟨he, ?_⟩⟩
    simp
  · rintro ⟨p,hp⟩
    exact ((relativeAuxiliary_conjugate_iff hr hr' p).mp hp).1

/-- Normalize the first odd coordinate to one for each genuine character. -/
def normalizedAuxiliaryCocycle (u : Fˣ)
    (μ : GenuineCharacter (pullbackExtension (coverExtension hl) (inducedExtension d).rightHom).inl) :=
  (auxiliaryCocycleGenuineEquiv hl u).symm (μ, 1)

theorem normalizedAuxiliaryCocycle_iff
    (μ : GenuineCharacter (pullbackExtension (coverExtension hl) (inducedExtension d).rightHom).inl) :
    (⟨r,hr⟩ = normalizedAuxiliaryCocycle hl u μ) ↔ weilMu hl hr = μ ∧ (r J).1 = 1 := by
  rw [normalizedAuxiliaryCocycle, Equiv.eq_symm_apply,
    auxiliaryCocycleGenuineEquiv_apply, Prod.mk.injEq]

end Langlands.Endoscopy.Cover.EndoscopicSL2
