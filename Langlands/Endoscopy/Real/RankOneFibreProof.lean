import Langlands.Endoscopy.Real.RankOneFibreStatement
import Langlands.Endoscopy.Real.RefinedIrreducibleLabelProof

/-! # Refined correspondence and corrected trace for an invariant line -/

open SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v t d

section

variable {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
  [TopologicalSpace A] [DiscreteTopology A] {C : Type t} [CommGroup C]
  {D : Type d} [Group D] (φ : A →* MulAut G) (ξ : G →ₜ* ℂˣ)
  (hi : ∀ a g, ξ (φ a g) = ξ g) (q : C ≃* A) (p : D →* C)

/-- On the normal subgroup the component character drops out. -/
private theorem lineFibre_restrict (l : ComponentExtension q.toMonoidHom 1) :
    ((lineFibre φ ξ hi q p).rep l).action.comp inl = (characterLine ξ).action := by
  apply MonoidHom.ext
  intro g
  change ((ξ g * l.val (q.symm 1) : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ =
    (ξ g : ℂ) • ContinuousLinearMap.id ℂ ℂ
  rw [map_one, map_one, mul_one]

/-- Evaluate an intertwiner on `1` along the component subgroup. -/
private theorem lineFibre_rep_injective (l k : ComponentExtension q.toMonoidHom 1)
    (h : ((lineFibre φ ξ hi q p).rep l).IsEquivalent ((lineFibre φ ξ hi q p).rep k)) :
    l = k := by
  obtain ⟨e, he⟩ := h
  change ℂ ≃L[ℂ] ℂ at e
  apply Subtype.ext
  ext c
  have h₁ := he (inr (q c)) (1 : ℂ)
  change e (((ξ 1 * l.val (q.symm (q c)) : ℂˣ) : ℂ) • (1 : ℂ)) =
    ((ξ 1 * k.val (q.symm (q c)) : ℂˣ) : ℂ) • e 1 at h₁
  rw [map_one, one_mul, one_mul, q.symm_apply_apply, map_smul] at h₁
  exact smul_left_injective ℂ ((map_ne_zero_iff e e.injective).mpr one_ne_zero) h₁

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- The dual trace equality on `D` determines the twist at every component. -/
private theorem lineFibre_twist (hp : Function.Surjective p)
    (l k : ComponentExtension q.toMonoidHom 1) (χ : A →* ℂˣ)
    (h : ∀ r, (characterRepresentation (k.val.comp p)).dual.character r⁻¹ =
      (χ (q (p r)) : ℂ) * (characterRepresentation (l.val.comp p)).dual.character r⁻¹)
    (a : A) : (k.val (q.symm a) : ℂ) = (χ a : ℂ) * (l.val (q.symm a) : ℂ) := by
  obtain ⟨r, hr⟩ := hp (q.symm a)
  simpa only [scalar_dual_character, MonoidHom.comp_apply, hr, q.apply_symm_apply] using h r

end

/-- The explicit line fibre is a correspondence and all its corrected weighted
traces equal the same corrected scalar integral. -/
theorem rankOneFibre : RankOneFibreStatement.{u,v,t,d} := by
  intro G _ _ A _ _ _ hA C _ D _ φ ξ hξ hi q p hp
  let B := lineFibre φ ξ hi q p
  have hlabel (l : B.Index) :=
    (refinedIrreducibleLabel p hp q.toMonoidHom 1 (B.label l)).2 l ⟨.refl _⟩
  refine ⟨⟨?_, fun l => ⟨(hlabel l).1, (hlabel l).2.1⟩,
    lineFibre_rep_injective φ ξ hi q p, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    change ComponentExtension q.toMonoidHom 1 at l
    let ν := l.val.comp q.symm.toMonoidHom
    refine ⟨characterLine_irreducible _, characterLine_unitary (extendLine φ ξ hi ν) ?_,
      (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ), ?_⟩
    · intro g
      change (ξ g.left * ν g.right) ^ 2 = 1
      rw [mul_pow, hξ, one_mul, ← map_pow, hA, map_one]
    · intro g x
      exact congrArg (fun T : ℂ →L[ℂ] ℂ => T x)
        (DFunLike.congr_fun (lineFibre_restrict φ ξ hi q p l) g).symm
  · intro l k he
    have hu := (refinedIrreducibleLabel p hp q.toMonoidHom 1 (B.label l)).1.mp
      ⟨(hlabel l).1, (hlabel l).2.1⟩
    exact hu.unique ⟨.refl _⟩ he
  · intro V _ _ _ L hL hc
    obtain ⟨l, ⟨e⟩, _⟩ := (refinedIrreducibleLabel p hp q.toMonoidHom 1 L).1.mp ⟨hL, hc⟩
    exact ⟨l, ⟨e.symm⟩⟩
  · intro l k χ h
    change ComponentExtension q.toMonoidHom 1 at l k
    refine ⟨ContinuousLinearEquiv.refl ℂ ℂ, ?_⟩
    intro g x
    change ℂ at x
    change ((ξ g.left * k.val (q.symm g.right) : ℂˣ) : ℂ) * x =
      (χ g.right : ℂ) * (((ξ g.left * l.val (q.symm g.right) : ℂˣ) : ℂ) * x)
    rw [Units.val_mul, Units.val_mul, lineFibre_twist q p hp l k χ h, mul_left_comm
      (ξ g.left : ℂ) (χ g.right : ℂ), mul_assoc]
  · intro H _ _ μ f hf r ε l
    dsimp only
    rw [lineFibre_operator φ ξ hi q p r ε l, lineFibre_restrict φ ξ hi q p l]
    exact twistedTrace_scale H μ f (T := ContinuousLinearMap.id ℂ ℂ)
      (characterLine_trace ξ H μ f hf) _

end Langlands.Endoscopy.Real
