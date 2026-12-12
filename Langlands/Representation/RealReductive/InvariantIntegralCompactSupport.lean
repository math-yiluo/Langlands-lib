import Langlands.Representation.RealReductive.RhoCoverProduct
import Langlands.Representation.RealReductive.CartanConjugateCompact
import Langlands.Representation.RealReductive.InvariantIntegral
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-!
# Compact support of the invariant integral

For a linear real reductive group `R` with connected real points, a θ-stable Cartan subalgebra
`𝔥`, a positive system `P`, a measure `ν` on `H\⁰G` and a compactly supported `f : ⁰G → ℂ`,
Harish-Chandra's invariant integral `F_f = R.invariantIntegral 𝔥 P ν f` has compact support on
the ρ-cover of `H` (`hasCompactSupport_invariantIntegral`).

Let `C ⊆ G` be the image of the support of `f`. If `F_f(h, z) ≠ 0` then the orbit integrand
`H x ↦ f(x⁻¹ h x)` is not identically zero, so `x⁻¹ h x ∈ C` for some `x`, and `h` lies in the
compact set `K ⊆ H` of `exists_isCompact_cartanSubgroup_of_conj_mem`. On `K` the values
`ξ_{2ρ}(h) = z²` are bounded above and away from zero, so `|z|` lies in a compact annulus;
the ρ-cover is closed in `H × ℂˣ` (`isClosed_rhoCover`), so the points `(h, z)` of the cover
with `h ∈ K` form a compact set.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Langlands.QuotientIntegration

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

/-- A complex number whose squared norm is at most `M` has norm at most `max M 1`. -/
theorem norm_le_max_of_sq_le {w : ℂ} {M : ℝ} (h : ‖w‖ ^ 2 ≤ M) : ‖w‖ ≤ max M 1 := by
  rcases le_or_gt ‖w‖ 1 with h1 | h1
  · exact h1.trans (le_max_right _ _)
  · exact ((le_self_pow₀ h1.le two_ne_zero).trans h).trans (le_max_left _ _)

/-- A closed annulus `a ≤ |z| ≤ b` with `0 < a` is compact in `ℂˣ`. -/
theorem isCompact_units_annulus {a b : ℝ} (ha : 0 < a) :
    IsCompact {z : ℂˣ | a ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ b} := by
  rw [Units.isEmbedding_val₀.isCompact_iff]
  have himage : (Units.val '' {z : ℂˣ | a ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ b}) =
      {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hw
      have hw0 : w ≠ 0 := by
        intro h0
        have h1 : a ≤ ‖w‖ := hw.1
        rw [h0, norm_zero] at h1
        linarith
      exact ⟨Units.mk0 w hw0, hw, rfl⟩
  rw [himage]
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := b)).subset fun w hw => ?_)
  simpa using hw.2

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The ρ-cover is closed in `H × ℂˣ`. -/
theorem isClosed_rhoCover (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (P : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    IsClosed (R.rhoCover 𝔥 P : Set (R.cartanSubgroup 𝔥 × ℂˣ)) :=
  isClosed_eq (continuous_snd.pow 2) ((continuous_rhoSquareCharacter (R := R) (𝔥 := 𝔥) P).comp continuous_fst)

/-- **Compact support of the invariant integral**: for `R` with connected real points and
compactly supported `f`, `F_f` has compact support on the ρ-cover. -/
theorem hasCompactSupport_invariantIntegral (hR : R.IsConnectedRealPoints)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    {f : R.zeroGroup → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (R.invariantIntegral 𝔥 P ν f) := by
  have hI : R.IsInnerType := connectedRealPointsInnerType _ _ R hR
  have : T2Space G := R.t2Space
  let C : Set G := ((↑) : R.zeroGroup → G) '' tsupport f
  have hC : IsCompact C := hf.isCompact.image continuous_subtype_val
  obtain ⟨K, hK, hmem⟩ := R.exists_isCompact_cartanSubgroup_of_conj_mem hI h𝔥 hC
  -- the orbital integral vanishes off `K`
  have hzero (h : R.cartanSubgroup 𝔥) (hh : h ∉ K) :
      cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f = 0 := by
    have hHc : R.cartanSubgroup 𝔥 ≤ Subgroup.centralizer {(h : R.zeroGroup)} := fun x hx => by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact (R.commute_of_mem_cartanSubgroup hR h𝔥.1 hx h.2).eq
    have hfun : centralizingOrbitFunction (R.cartanSubgroup 𝔥) (h : R.zeroGroup) f = 0 := by
      funext q
      refine Quotient.inductionOn q fun y => ?_
      rw [centralizingOrbitFunction_mk hHc]
      by_contra hne
      refine hh (hmem h (y : G) ⟨y⁻¹ * (h : R.zeroGroup) * y, subset_tsupport f hne, ?_⟩)
      simp
    simp [cartanOrbitalIntegral, hfun]
  -- bounds for `ξ_{2ρ}` on `K`
  let ρ2 := R.rhoSquareCharacter 𝔥 P
  have hρ := continuous_rhoSquareCharacter (R := R) (𝔥 := 𝔥) P
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    ((Units.continuous_val.comp hρ).norm.continuousOn)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    ((Units.continuous_coe_inv.comp hρ).norm.continuousOn)
  let a : ℝ := (max M₂ 1)⁻¹
  let b : ℝ := max M₁ 1
  have ha : 0 < a := inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))
  let Z : Set ℂˣ := {z : ℂˣ | a ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ b}
  have hZ : IsCompact Z := isCompact_units_annulus ha
  let Kc : Set (R.rhoCover 𝔥 P) := Subtype.val ⁻¹' (K ×ˢ Z)
  have hKc : IsCompact Kc :=
    (R.isClosed_rhoCover 𝔥 P).isClosedEmbedding_subtypeVal.isCompact_preimage (hK.prod hZ)
  refine HasCompactSupport.intro hKc fun x hx => ?_
  have hx1 : (x : R.cartanSubgroup 𝔥 × ℂˣ).1 ∉ K := by
    intro hK1
    apply hx
    refine ⟨hK1, ?_⟩
    have hsq : (x : R.cartanSubgroup 𝔥 × ℂˣ).2 ^ 2 = ρ2 (x : R.cartanSubgroup 𝔥 × ℂˣ).1 := x.2
    have h1 := hM₁ _ hK1
    have h2 := hM₂ _ hK1
    rw [norm_norm, Function.comp_apply, ← hsq, Units.val_pow_eq_pow_val, norm_pow] at h1
    rw [norm_norm, Function.comp_apply, ← hsq, ← inv_pow, Units.val_pow_eq_pow_val,
      norm_pow, Units.val_inv_eq_inv_val, norm_inv] at h2
    refine ⟨?_, norm_le_max_of_sq_le h1⟩
    have h2' := norm_le_max_of_sq_le (w := ((((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ))⁻¹)
      (M := M₂) (by rw [norm_inv]; exact h2)
    rw [norm_inv] at h2'
    exact inv_le_of_inv_le₀ (norm_pos_iff.mpr (Units.ne_zero _)) h2'
  simp only [invariantIntegral, hzero _ hx1, mul_zero]

end Langlands.RealReductive.RealReductiveGroup
