import Langlands.Endoscopy.Real.WhittakerNormalizedExtensionStatement
import Langlands.Endoscopy.Real.BoundedExtensionTwistProof
import Langlands.Representation.Archimedean.WhittakerAutomorphismProof
import Mathlib.GroupTheory.OrderOfElement

/-! # The unitary extension fixing the smooth Whittaker functionals -/

set_option autoImplicit false
open scoped InnerProductSpace Manifold ContDiff
open SemidirectProduct Langlands.Archimedean Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u h g w a

namespace WhittakerNormalization

variable {𝔤 : Type u} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
  {H : Type h} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
  {G : Type g} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  (π : HilbertRepresentation.{g,w} G) (ℓ : smoothVectors I π.action →ₗ[ℂ] ℂ)

/-- If the unitary operator implementing `θ` acts by a scalar on the functional,
there is a unique bounded intertwiner for `θ` fixing that functional. -/
private theorem normalize (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (v₀ : smoothVectors I π.action) (hv₀ : ℓ v₀ ≠ 0)
    (θ : MulAut G) (U : π.Space ≃ₗᵢ[ℂ] π.Space)
    (hU : ∀ g x, U (π.action g x) = π.action (θ g) (U x))
    (T : smoothVectors I π.action ≃ₗ[ℂ] smoothVectors I π.action)
    (hT : ∀ v, (T v).val = U v.val) (c : ℂ) (hc : ∀ v, ℓ (T v) = c * ℓ v) :
    ∃ S : π.Space →L[ℂ] π.Space,
      (∀ g x, S (π.action g x) = π.action (θ g) (S x)) ∧
      (∀ v : smoothVectors I π.action, ∃ y : smoothVectors I π.action,
        y.val = S v.val ∧ ℓ y = ℓ v) ∧
      (∃ r : ℝ, 0 ≤ r ∧ ∀ x, ‖S x‖ = r * ‖x‖) ∧
      ∀ V : π.Space →L[ℂ] π.Space,
        (∀ g x, V (π.action g x) = π.action (θ g) (V x)) →
        (∀ v : smoothVectors I π.action, ∃ y : smoothVectors I π.action,
          y.val = V v.val ∧ ℓ y = ℓ v) → V = S := by
  have hc0 : c ≠ 0 := by
    intro hz
    have h := hc (T.symm v₀)
    rw [T.apply_symm_apply, hz, zero_mul] at h
    exact hv₀ h
  refine ⟨c⁻¹ • U.toLinearIsometry.toContinuousLinearMap, ?_, ?_,
    ⟨‖c⁻¹‖, norm_nonneg _, ?_⟩, ?_⟩
  · intro g x
    change c⁻¹ • U (π.action g x) = π.action (θ g) (c⁻¹ • U x)
    rw [hU, map_smul]
  · intro v
    refine ⟨c⁻¹ • T v, ?_, ?_⟩
    · change c⁻¹ • (T v).val = c⁻¹ • U v.val
      rw [hT]
    · rw [map_smul, smul_eq_mul, hc, inv_mul_cancel_left₀ hc0]
  · intro x
    change ‖c⁻¹ • U x‖ = _
    rw [norm_smul, U.norm_map]
  · intro V hV hfix
    obtain ⟨d, hd⟩ := exists_eq_scalar_of_unitary_commute π.action hu hi
      (U.symm.toLinearIsometry.toContinuousLinearMap.comp V) (by
        intro g
        apply ContinuousLinearMap.ext
        intro x
        change U.symm (V (π.action g x)) = π.action g (U.symm (V x))
        apply U.injective
        rw [U.apply_symm_apply, hV, hU, U.apply_symm_apply])
    have hVU (x : π.Space) : V x = d • U x := by
      have h : U.symm (V x) = d • x := DFunLike.congr_fun hd x
      rw [← map_smul, ← h, U.apply_symm_apply]
    obtain ⟨y, hy, hℓy⟩ := hfix v₀
    have he : y = d • T v₀ := by
      apply Subtype.ext
      change y.val = d • (T v₀).val
      rw [hy, hVU, hT]
    have hdc : d * c = 1 := by
      apply mul_right_cancel₀ hv₀
      rw [one_mul, mul_assoc, ← hc, ← smul_eq_mul, ← map_smul, ← he, hℓy]
    have hd' : d = c⁻¹ := eq_inv_of_mul_eq_one_left hdc
    apply ContinuousLinearMap.ext
    intro x
    rw [hVU, hd']
    rfl

/-- A linear similarity in an action of a finite group preserves inner products. -/
private theorem isometry {A : Type a} [Group A] [Finite A]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    (S : A →* (E →L[ℂ] E)) (b : A) (r : ℝ) (hr : 0 ≤ r) (hn : ∀ x, ‖S b x‖ = r * ‖x‖) :
    ∀ x y, ⟪S b x, S b y⟫_ℂ = ⟪x, y⟫_ℂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hp (n : ℕ) : ‖S (b ^ n) v‖ = r ^ n * ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, hn, ih, pow_succ', mul_assoc]
  have hr1 : r = 1 := by
    apply (pow_left_inj₀ hr zero_le_one (orderOf_pos b).ne').mp
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
    rw [← hp, pow_orderOf_eq_one, map_one, one_apply_eq_self, one_pow, one_mul]
  apply (LinearMap.norm_map_iff_inner_map_map (S b).toLinearMap).mp
  intro x
  change ‖S b x‖ = ‖x‖
  rw [hn, hr1, one_mul]

end WhittakerNormalization

/-- Stability and the invariant Whittaker line give a continuous unitary extension.
Its character twists are detected on a single nonzero functional. -/
theorem whittakerNormalizedExtension : WhittakerNormalizedExtensionStatement.{u,h,g,w,a} := by
  intro 𝔤 _ _ H _ I G _ _ _ _ A _ _ _ _ φ hφ π hi hu hstable N χ hχ ℓ hne hℓ hspan
  let : Nontrivial π.Space := hi.1
  obtain ⟨v₀, hv₀⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  have hφi (b : A) : ContMDiff I I ∞ ((φ b).symm : G → G) := by
    have h := hφ b⁻¹
    rw [map_inv] at h
    exact h
  choose U hU using hstable
  choose T hT _ hWh using fun b => whittakerAutomorphism I π.action (φ b) (hφ b) (hφi b)
    (U b).toContinuousLinearEquiv (hU b)
  choose c hc using fun b => hspan _ (hWh b N N χ χ (hχ b) ℓ hℓ)
  choose S hcov hfix hscale huniq using fun b =>
    WhittakerNormalization.normalize I π ℓ hi hu v₀ hv₀ (φ b) (U b) (hU b) (T b)
      (hT b) (c b) (fun v => DFunLike.congr_fun (hc b) v)
  -- Normalization is preserved by composition, so uniqueness gives both laws.
  let R : A →* (π.Space →L[ℂ] π.Space) := {
    toFun := S
    map_one' := by
      symm
      apply huniq
      · intro g x
        rw [map_one, MulAut.one_apply, one_apply_eq_self, one_apply_eq_self]
      · exact fun v => ⟨v, rfl, rfl⟩
    map_mul' := by
      intro b d
      symm
      apply huniq
      · intro g x
        change S b (S d (π.action g x)) = π.action (φ (b * d) g) (S b (S d x))
        rw [hcov, hcov, map_mul, MulAut.mul_apply]
      · intro v
        obtain ⟨y, hy, ey⟩ := hfix d v
        obtain ⟨z, hz, ez⟩ := hfix b y
        exact ⟨z, by rw [hz, hy, mul_apply_eq_comp], ez.trans ey⟩
  }
  have move (b : A) (g : G) : R b * π.action g = π.action (φ b g) * R b :=
    ContinuousLinearMap.ext (hcov b g)
  let W : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space) := {
    toFun := fun p => π.action p.left * R p.right
    map_one' := by simp
    map_mul' := by
      intro p q
      simp only [mul_left, mul_right, map_mul, mul_assoc]
      rw [← mul_assoc (R p.right), move, mul_assoc]
  }
  have res : W.comp inl = π.action := by
    apply MonoidHom.ext
    intro g
    change π.action g * R 1 = π.action g
    rw [map_one, mul_one]
  have fixed (b : A) (v : smoothVectors I π.action) : ∃ y : smoothVectors I π.action,
      y.val = W (inr b) v.val ∧ ℓ y = ℓ v := by
    change ∃ y : smoothVectors I π.action, y.val = (π.action 1 * R b) v.val ∧ ℓ y = ℓ v
    rw [map_one, one_mul]
    exact hfix b v
  refine ⟨W, res, ?_, ?_, ?_, ?_⟩
  · have hR : Continuous (fun p : A × π.Space => R p.1 p.2) :=
      continuous_prod_of_discrete_left.mpr fun b => (R b).continuous
    have hp : Continuous (fun p : G × π.Space => π.action p.1 p.2) := π.continuous_action
    exact hp.comp (((continuous_left φ).comp continuous_fst).prodMk
      (hR.comp (((continuous_right φ).comp continuous_fst).prodMk continuous_snd)))
  · intro p x y
    change ⟪π.action p.left (R p.right x), π.action p.left (R p.right y)⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hu]
    obtain ⟨r, hr, hn⟩ := hscale p.right
    exact WhittakerNormalization.isometry R p.right r hr hn x y
  · intro ℓ' hℓ' b v
    obtain ⟨z, rfl⟩ := hspan ℓ' hℓ'
    obtain ⟨y, hy, ey⟩ := fixed b v
    exact ⟨y, hy, by simp [ey]⟩
  · intro P hP ε
    constructor
    · intro he
      obtain ⟨δ, hδ, -⟩ := boundedExtensionTwist π hi hu W P res hP
      have same (b : A) : (δ b : ℂ) = (ε b : ℂ) := by
        obtain ⟨y, hy, ey⟩ := fixed b v₀
        obtain ⟨z, hz, ez⟩ := he b v₀
        have e : z = (δ b : ℂ) • y := by
          apply Subtype.ext
          change z.val = (δ b : ℂ) • y.val
          rw [hz, hδ, hy, right_inr]
        rw [e, map_smul, smul_eq_mul, ey] at ez
        exact mul_right_cancel₀ hv₀ ez
      intro p x
      rw [hδ, same]
    · intro he b v
      obtain ⟨y, hy, ey⟩ := fixed b v
      refine ⟨(ε b : ℂ) • y, ?_, ?_⟩
      · change (ε b : ℂ) • y.val = P (inr b) v.val
        rw [hy, he, right_inr]
      · rw [map_smul, smul_eq_mul, ey]

end Langlands.Endoscopy.Real
