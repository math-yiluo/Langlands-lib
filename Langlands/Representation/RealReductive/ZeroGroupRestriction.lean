import Langlands.Representation.RealReductive.CompactCentreTraceTransfer
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-!
# Restriction of Hilbert representations from `G` to `⁰G`

Let `R : RealReductiveGroup 𝔸 G` be of inner type, so that `G = ⁰G · A_G` with
`A_G = R.splitComponent` central, and let `χ : A_G →* ℂˣ` be a character. Say that a Hilbert
representation `π` of `G` has `A_G`-character `χ⁻¹` if `π(a) x = χ(a)⁻¹ x` for `a ∈ A_G`. Then
`π(g) = χ(a)⁻¹ π(m)` for `g = m a` (`action_eq_smul_action_zeroProjection`), and this module
proves:

* `extendRepresentation`: every Hilbert representation `σ` of `⁰G` extends to the
  representation `g ↦ χ(a)⁻¹ σ(m)` of `G` on the same space, which has `A_G`-character `χ⁻¹`
  if `χ` is continuous and whose restriction to `⁰G` is `σ`;
* `isEquivalent_iff_restrict`, `isIrreducible_iff_restrict`, `isUnitary_iff_restrict`: for
  representations with `A_G`-character `χ⁻¹`, equivalence and irreducibility hold for `G` if
  and only if they hold for the restrictions to `⁰G`, and, on a nonzero space, `π` is unitary
  if and only if `π|⁰G` is unitary and `|χ| = 1`;
* `isAdmissible_iff_restrict`: for every Hilbert representation `π` of `G`, admissibility for
  `K = R.maximalCompact` is admissibility of `π|⁰G` for `(R.zeroReductive hR).maximalCompact`,
  the same group `K ⊆ ⁰G` (`maximalCompactEquiv`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType) (χ : R.splitComponent →* ℂˣ)

/-! ## Representations with a prescribed `A_G`-character -/

/-- For `π` with `A_G`-character `χ⁻¹`, `π(g) = χ(a)⁻¹ π(m)` where `g = m a`, `m ∈ ⁰G`,
`a ∈ A_G`. -/
theorem action_eq_smul_action_zeroProjection (π : HilbertRepresentation.{v, w} G)
    (hπ : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x)
    (g : G) (x : π.Space) :
    π.action g x =
      (χ (R.splitProjection hR g) : ℂ)⁻¹ • π.action (R.zeroProjection hR g : G) x := by
  conv_lhs => rw [← R.zeroProjection_mul_splitProjection hR g, map_mul]
  change π.action _ (π.action _ x) = _
  rw [hπ, map_smul]

/-- **Extension from `⁰G` to `G`** by the character `χ⁻¹` of `A_G`: the representation
`m a ↦ χ(a)⁻¹ σ(m)` of `G = ⁰G · A_G` on the space of `σ`. -/
def extendRepresentation (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    (σ : HilbertRepresentation.{v, w} R.zeroGroup) : HilbertRepresentation.{v, w} G where
  Space := σ.Space
  action :=
    { toFun := fun g => (χ (R.splitProjection hR g) : ℂ)⁻¹ • σ.action (R.zeroProjection hR g)
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, Units.val_mul, mul_inv]
        rw [smul_mul_smul_comm] }
  continuous_action := by
    have hc : Continuous fun g : G => (χ (R.splitProjection hR g) : ℂ)⁻¹ :=
      (hχ.comp (R.continuous_splitProjection hR)).inv₀ fun g => Units.ne_zero _
    have hσ : Continuous fun p : G × σ.Space => σ.action (R.zeroProjection hR p.1) p.2 :=
      σ.continuous_action.comp ((R.continuous_zeroProjection hR).prodMap continuous_id)
    exact ((hc.comp continuous_fst).smul hσ).congr fun p => rfl

@[simp] theorem extendRepresentation_action_apply
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    (σ : HilbertRepresentation.{v, w} R.zeroGroup) (g : G) (x : σ.Space) :
    (R.extendRepresentation hR χ hχ σ).action g x =
      (χ (R.splitProjection hR g) : ℂ)⁻¹ • σ.action (R.zeroProjection hR g) x :=
  rfl

/-- The extension has `A_G`-character `χ⁻¹`. -/
theorem extendRepresentation_action_splitComponent
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    (σ : HilbertRepresentation.{v, w} R.zeroGroup) (a : R.splitComponent)
    (x : (R.extendRepresentation hR χ hχ σ).Space) :
    (R.extendRepresentation hR χ hχ σ).action (a : G) x = (χ a : ℂ)⁻¹ • x := by
  change (χ (R.splitProjection hR (a : G)) : ℂ)⁻¹ • σ.action (R.zeroProjection hR (a : G)) x = _
  rw [splitProjection_splitComponent, zeroProjection_splitComponent, map_one]
  rfl

/-- The restriction of the extension of `σ` to `⁰G` is equivalent to `σ`, by the identity of
the common space. -/
theorem isEquivalent_restrict_extendRepresentation
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    (σ : HilbertRepresentation.{v, w} R.zeroGroup) :
    σ.IsEquivalent ((R.extendRepresentation hR χ hχ σ).restrict R.zeroGroup) := by
  refine ⟨ContinuousLinearEquiv.refl ℂ σ.Space, fun m x => ?_⟩
  change σ.action m x =
    (χ (R.splitProjection hR (m : G)) : ℂ)⁻¹ • σ.action (R.zeroProjection hR (m : G)) x
  rw [splitProjection_zeroGroup, zeroProjection_zeroGroup, map_one, Units.val_one, inv_one,
    one_smul]

include hR in
/-- Two representations with `A_G`-character `χ⁻¹` are equivalent if and only if their
restrictions to `⁰G` are. -/
theorem isEquivalent_iff_restrict (π π' : HilbertRepresentation.{v, w} G)
    (hπ : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x)
    (hπ' : ∀ (a : R.splitComponent) (x : π'.Space), π'.action (a : G) x = (χ a : ℂ)⁻¹ • x) :
    π.IsEquivalent π' ↔ (π.restrict R.zeroGroup).IsEquivalent (π'.restrict R.zeroGroup) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun m x => he m x⟩
  · rintro ⟨e, he⟩
    let e' : π.Space ≃L[ℂ] π'.Space := e
    refine ⟨e', fun g x => ?_⟩
    have h : e' (π.action (R.zeroProjection hR g : G) x) =
        π'.action (R.zeroProjection hR g : G) (e' x) := he (R.zeroProjection hR g) x
    rw [R.action_eq_smul_action_zeroProjection hR χ π hπ,
      R.action_eq_smul_action_zeroProjection hR χ π' hπ', map_smul, h]

include hR in
/-- A representation with `A_G`-character `χ⁻¹` is irreducible if and only if its restriction to
`⁰G` is: a closed subspace is `G`-invariant if and only if it is `⁰G`-invariant, as `A_G` acts
by scalars. -/
theorem isIrreducible_iff_restrict (π : HilbertRepresentation.{v, w} G)
    (hπ : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x) :
    π.IsIrreducible ↔ (π.restrict R.zeroGroup).IsIrreducible := by
  unfold HilbertRepresentation.IsIrreducible Langlands.Archimedean.IsTopologicallyIrreducible
  refine and_congr Iff.rfl (forall_congr' fun W => imp_congr_right fun _ => imp_congr_left ?_)
  constructor
  · intro h m w hw
    exact h (m : G) w hw
  · intro h g w hw
    rw [R.action_eq_smul_action_zeroProjection hR χ π hπ]
    exact W.smul_mem _ (h (R.zeroProjection hR g) w hw)

include hR in
/-- On a nonzero space, a representation with `A_G`-character `χ⁻¹` is unitary if and only if
its restriction to `⁰G` is unitary and `|χ| = 1`. -/
theorem isUnitary_iff_restrict (π : HilbertRepresentation.{v, w} G)
    (hπ : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x)
    [Nontrivial π.Space] :
    π.IsUnitary ↔
      (π.restrict R.zeroGroup).IsUnitary ∧ ∀ a : R.splitComponent, ‖(χ a : ℂ)‖ = 1 := by
  constructor
  · intro h
    refine ⟨fun m x y => h m x y, fun a => ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
    have h1 : ‖π.action (a : G) x‖ = ‖x‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π.action (a : G) x), norm_eq_sqrt_re_inner (𝕜 := ℂ) x,
        h a x x]
    rw [hπ, norm_smul] at h1
    have h2 : ‖((χ a : ℂ))⁻¹‖ = 1 := by
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (h1.trans (one_mul _).symm)
    rwa [norm_inv, inv_eq_one] at h2
  · rintro ⟨h0, hχ⟩ g x y
    have h : inner ℂ (π.action (R.zeroProjection hR g : G) x)
        (π.action (R.zeroProjection hR g : G) y) = inner ℂ x y :=
      h0 (R.zeroProjection hR g) x y
    rw [R.action_eq_smul_action_zeroProjection hR χ π hπ g x,
      R.action_eq_smul_action_zeroProjection hR χ π hπ g y, inner_smul_left, inner_smul_right, h,
      ← mul_assoc, Complex.conj_mul', norm_inv, hχ]
    simp

/-! ## Admissibility -/

theorem mem_maximalCompact_zeroReductive_iff (k : R.zeroGroup) :
    k ∈ (R.zeroReductive hR).maximalCompact ↔ (k : G) ∈ R.maximalCompact := by
  rw [zeroReductive_maximalCompact, Subgroup.mem_subgroupOf]

/-- The maximal compact subgroup of `R.zeroReductive hR` is `K = R.maximalCompact`, viewed in
`⁰G`. -/
def maximalCompactEquiv : (R.zeroReductive hR).maximalCompact ≃ₜ* R.maximalCompact where
  toFun k := ⟨((k : R.zeroGroup) : G), (R.mem_maximalCompact_zeroReductive_iff hR k).mp k.2⟩
  invFun k := ⟨⟨k, R.maximalCompact_le_zeroGroup k.2⟩,
    (R.mem_maximalCompact_zeroReductive_iff hR _).mpr k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp] theorem coe_maximalCompactEquiv (k : (R.zeroReductive hR).maximalCompact) :
    (R.maximalCompactEquiv hR k : G) = ((k : R.zeroGroup) : G) :=
  rfl

/-- The `K`-intertwiners into `π` and into `π|⁰G` are the same, for matrix representations
corresponding under `maximalCompactEquiv`. -/
theorem intertwiners_restrict (π : HilbertRepresentation.{v, w} G) (d : ℕ)
    (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ)
    (τ₀ : (R.zeroReductive hR).maximalCompact →* Matrix (Fin d) (Fin d) ℂ)
    (hτ : ∀ k, τ₀ k = τ (R.maximalCompactEquiv hR k)) :
    Langlands.Archimedean.intertwiners π.action R.maximalCompact d τ =
      Langlands.Archimedean.intertwiners (π.restrict R.zeroGroup).action
        (R.zeroReductive hR).maximalCompact d τ₀ := by
  ext T
  constructor
  · intro h k x
    rw [hτ]
    exact h (R.maximalCompactEquiv hR k) x
  · intro h k x
    have h' := h ((R.maximalCompactEquiv hR).symm k) x
    rw [hτ, ContinuousMulEquiv.apply_symm_apply] at h'
    exact h'

/-- **Admissibility is the same for `π` and `π|⁰G`.** -/
theorem isAdmissible_iff_restrict (π : HilbertRepresentation.{v, w} G) :
    Langlands.Archimedean.IsAdmissible π.action R.maximalCompact ↔
      Langlands.Archimedean.IsAdmissible (π.restrict R.zeroGroup).action
        (R.zeroReductive hR).maximalCompact := by
  constructor
  · intro h d τ₀ hτ₀
    let τ := τ₀.comp (R.maximalCompactEquiv hR).symm.toMulEquiv.toMonoidHom
    have hτ : Continuous τ := hτ₀.comp (R.maximalCompactEquiv hR).symm.continuous
    rw [← R.intertwiners_restrict hR π d τ τ₀ fun k => by
      simp only [τ, MonoidHom.comp_apply]
      congr 1]
    exact h d τ hτ
  · intro h d τ hτ
    let τ₀ := τ.comp (R.maximalCompactEquiv hR).toMulEquiv.toMonoidHom
    have hτ₀ : Continuous τ₀ := hτ.comp (R.maximalCompactEquiv hR).continuous
    rw [R.intertwiners_restrict hR π d τ τ₀ fun k => rfl]
    exact h d τ₀ hτ₀

end Langlands.RealReductive.RealReductiveGroup
