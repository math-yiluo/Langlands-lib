import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationJacobian
import Langlands.Analysis.Local.QuotientWeilKernel
import Langlands.Analysis.OpenBranchPushforward

/-! # Local and global Weyl integration for a commutative closed subgroup

For a closed commutative subgroup `H` of a linear Lie group `G`, the conjugation map
`(H x, u) ↦ x⁻¹ u x` from `H \ G × H` to `G` pushes `ν ⊗ |D| μH` forward to Haar measure near
every point `(H g₀, u₀)` with nonzero Weyl denominator `D(u₀) = det (1 - Ad(u₀⁻¹))` on `𝔤 / 𝔥`
(`IsExpLieAlgebra.exists_conjOrbitMap_pushforward`), and to `m` times Haar measure on the
conjugates of the regular set when the regular fibres have `m` points
(`IsExpLieAlgebra.map_conjOrbitMap_eq_smul`). -/

noncomputable section

open Set Filter NormedSpace MeasureTheory
open scoped Topology ContDiff ENNReal

set_option autoImplicit false

namespace Langlands.LinearLieGroup

section Slices

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {𝔤 : Submodule ℝ 𝔸} {d : ℕ}
  (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}

theorem proj_sliceX (hp : ∀ z, p (p z) = p z) (v : Fin d → ℝ) : p (sliceX b p v) = 0 := by
  simp [sliceX, hp]

theorem proj_sliceY (hp : ∀ z, p (p z) = p z) (v : Fin d → ℝ) :
    p (sliceY b p v) = sliceY b p v := by
  simp [sliceY, hp]

theorem sliceX_equivFun_add {X Y : 𝔤} (hX : p X = 0) (hY : p Y = Y) :
    sliceX b p (b.equivFun (X + Y)) = X := by
  show (LinearMap.id - p : 𝔤 →ₗ[ℝ] 𝔤) (b.equivFun.symm (b.equivFun (X + Y))) = X
  rw [LinearEquiv.symm_apply_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add, hX, hY]
  abel

theorem sliceY_equivFun_add {X Y : 𝔤} (hX : p X = 0) (hY : p Y = Y) :
    sliceY b p (b.equivFun (X + Y)) = Y := by
  show p (b.equivFun.symm (b.equivFun (X + Y))) = Y
  rw [LinearEquiv.symm_apply_apply, map_add, hX, hY, zero_add]

variable (p) in
/-- The coordinate box `‖X‖ < r`, `‖Y‖ < R` in the slice coordinates `X = sliceX b p v`,
`Y = sliceY b p v`. -/
def sliceBox (r R : ℝ) : Set (Fin d → ℝ) :=
  {v | ‖sliceX b p v‖ < r ∧ ‖sliceY b p v‖ < R}

theorem isOpen_sliceBox (r R : ℝ) : IsOpen (sliceBox b p r R) :=
  ((sliceX b p).continuous_of_finiteDimensional.norm.isOpen_preimage _ isOpen_Iio).inter
    ((sliceY b p).continuous_of_finiteDimensional.norm.isOpen_preimage _ isOpen_Iio)

theorem equivFun_add_mem_sliceBox (hp : ∀ z, p (p z) = p z) {r R : ℝ} {v₁ v₂ : Fin d → ℝ}
    (h₁ : ‖sliceX b p v₁‖ < r) (h₂ : ‖sliceY b p v₂‖ < R) :
    b.equivFun (sliceX b p v₁ + sliceY b p v₂) ∈ sliceBox b p r R := by
  refine ⟨?_, ?_⟩
  · rwa [sliceX_equivFun_add b (proj_sliceX b hp v₁) (proj_sliceY b hp v₂)]
  · rwa [sliceY_equivFun_add b (proj_sliceX b hp v₁) (proj_sliceY b hp v₂)]

end Slices

section Decomposition

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {d : ℕ}

namespace IsExpLieAlgebra

variable (h : IsExpLieAlgebra G 𝔤)

omit [FiniteDimensional ℝ 𝔸] in
/-- **Uniqueness of the decomposition `a · exp(-X)`.** Let `p` project `𝔤` onto `W`, let
`exp W ⊆ H`, let the translation chart be injective on the box of radius `r₀`, let the elements
of `H` in `N` be exponentials of vectors of `W` of norm `< r₀`, and let `exp(-X₁) exp(X₂) ∈ N`
for the transverse coordinates of the box `‖X‖ < r ≤ r₀`, `‖Y‖ < r₀`. If
`exp(Y₁) exp(-X₁) = a · exp(-X₂)` with `a ∈ H` and both points in that box, then `X₁ = X₂` and
`a = exp(Y₁)`. -/
theorem eq_of_translationChart_eq_mul (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    (hp : ∀ z, p (p z) = p z) {H : Subgroup G} {W : Submodule ℝ 𝔤}
    (hpW : ∀ z, p z ∈ W) (hWp : ∀ z ∈ W, p z = z) (hexp : ∀ Y ∈ W, h.expG Y ∈ H)
    {r r₀ : ℝ} (hr : r ≤ r₀) (hinj : InjOn (h.translationChart b p) (sliceBox b p r₀ r₀))
    {N : Set G} (hN : ∀ a ∈ H, a ∈ N → ∃ Y ∈ W, ‖Y‖ < r₀ ∧ a = h.expG Y)
    (hsmall : ∀ v₁ ∈ sliceBox b p r r₀, ∀ v₂ ∈ sliceBox b p r r₀,
      h.expG (-sliceX b p v₁) * h.expG (sliceX b p v₂) ∈ N)
    {v₁ v₂ : Fin d → ℝ} (h₁ : v₁ ∈ sliceBox b p r r₀) (h₂ : v₂ ∈ sliceBox b p r r₀)
    {a : G} (ha : a ∈ H) (heq : h.translationChart b p v₁ = a * h.expG (-sliceX b p v₂)) :
    sliceX b p v₁ = sliceX b p v₂ ∧ a = h.expG (sliceY b p v₁) := by
  set X₁ := sliceX b p v₁ with hX₁
  set X₂ := sliceX b p v₂ with hX₂
  set Y₁ := sliceY b p v₁ with hY₁
  have hY₁W : Y₁ ∈ W := hpW _
  have key : h.expG (-X₁) * h.expG X₂ = h.expG (-Y₁) * a := by
    have e : h.expG Y₁ * h.expG (-X₁) = a * h.expG (-X₂) := heq
    simp only [h.expG_neg] at e ⊢
    calc (h.expG X₁)⁻¹ * h.expG X₂
        = (h.expG Y₁)⁻¹ * (h.expG Y₁ * (h.expG X₁)⁻¹) * h.expG X₂ := by group
      _ = (h.expG Y₁)⁻¹ * (a * (h.expG X₂)⁻¹) * h.expG X₂ := by rw [e]
      _ = (h.expG Y₁)⁻¹ * a := by group
  have hmemH : h.expG (-X₁) * h.expG X₂ ∈ H := by
    rw [key]
    exact H.mul_mem (hexp _ (W.neg_mem hY₁W)) ha
  obtain ⟨Y', hY'W, hY'r, hY'⟩ := hN _ hmemH (hsmall v₁ h₁ v₂ h₂)
  have hX₁0 : p X₁ = 0 := proj_sliceX b hp v₁
  have hX₂0 : p X₂ = 0 := proj_sliceX b hp v₂
  have hY'p : p Y' = Y' := hWp _ hY'W
  have e1 : h.translationChart b p (b.equivFun (X₁ + 0)) = h.expG (-X₁) := by
    rw [translationChart, sliceX_equivFun_add b hX₁0 (map_zero p),
      sliceY_equivFun_add b hX₁0 (map_zero p), h.expG_zero, one_mul]
  have e2 : h.translationChart b p (b.equivFun (X₂ + Y')) = h.expG (-X₁) := by
    rw [translationChart, sliceX_equivFun_add b hX₂0 hY'p, sliceY_equivFun_add b hX₂0 hY'p, ← hY',
      h.expG_neg X₂]
    group
  have m1 : b.equivFun (X₁ + 0) ∈ sliceBox b p r₀ r₀ := by
    refine ⟨?_, ?_⟩
    · rw [sliceX_equivFun_add b hX₁0 (map_zero p)]
      exact h₁.1.trans_le hr
    · rw [sliceY_equivFun_add b hX₁0 (map_zero p), norm_zero]
      exact (norm_nonneg _).trans_lt h₁.2
  have m2 : b.equivFun (X₂ + Y') ∈ sliceBox b p r₀ r₀ := by
    refine ⟨?_, ?_⟩
    · rw [sliceX_equivFun_add b hX₂0 hY'p]
      exact h₂.1.trans_le hr
    · rw [sliceY_equivFun_add b hX₂0 hY'p]
      exact hY'r
  have hXY : X₁ + 0 = X₂ + Y' := b.equivFun.injective (hinj m1 m2 (e1.trans e2.symm))
  have hY'0 : Y' = 0 := by
    have := congrArg p hXY
    rwa [map_add, map_add, hX₁0, hX₂0, hY'p, map_zero, zero_add, zero_add, eq_comm] at this
  subst hY'0
  refine ⟨by simpa using hXY, ?_⟩
  have e3 : h.expG (-Y₁) * a = 1 := by rw [← key, hY', h.expG_zero]
  rw [h.expG_neg] at e3
  calc a = h.expG Y₁ * ((h.expG Y₁)⁻¹ * a) := by group
    _ = h.expG Y₁ := by rw [e3, mul_one]

omit [FiniteDimensional ℝ 𝔸] in
/-- The translation chart at the point with transverse coordinate `X₁` and `W`-coordinate `Y₂`. -/
theorem translationChart_equivFun_add (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    (hp : ∀ z, p (p z) = p z) (v₁ v₂ : Fin d → ℝ) :
    h.translationChart b p (b.equivFun (sliceX b p v₁ + sliceY b p v₂)) =
      h.expG (sliceY b p v₂) * h.expG (-sliceX b p v₁) := by
  rw [translationChart, sliceX_equivFun_add b (proj_sliceX b hp v₁) (proj_sliceY b hp v₂),
    sliceY_equivFun_add b (proj_sliceX b hp v₁) (proj_sliceY b hp v₂)]

/-- `H` is a commutative subgroup of `G` whose Lie algebra, in the exponential sense, is the
subspace `W` of `𝔤`: `exp W ⊆ H`; for every `ε > 0`, the elements of `H` in some neighbourhood of
`1` are exponentials of vectors of `W` of norm `< ε`; `H` is commutative; `W` is abelian; and
`Ad(a)` fixes `W` pointwise for `a ∈ H`. -/
structure IsAbelianLieSubgroup (H : Subgroup G) (W : Submodule ℝ 𝔤) : Prop where
  expG_mem : ∀ Y ∈ W, h.expG Y ∈ H
  exists_nhds : ∀ ε > 0, ∃ N ∈ 𝓝 (1 : G), ∀ a ∈ H, a ∈ N → ∃ Y ∈ W, ‖Y‖ < ε ∧ a = h.expG Y
  mul_comm : ∀ a ∈ H, ∀ c ∈ H, a * c = c * a
  commute : ∀ y ∈ W, ∀ z ∈ W, Commute (y : 𝔸) (z : 𝔸)
  adjoint_eq : ∀ a ∈ H, ∀ Y ∈ W, h.adjoint a Y = Y

end IsExpLieAlgebra

end Decomposition

section OrbitMap

variable {𝔸 : Type*} [NormedRing 𝔸] {G : Subgroup 𝔸ˣ}

open QuotientIntegration

/-- The conjugation map `(H x, u) ↦ x⁻¹ u x` on `H \ G × H`, for a commutative subgroup `H`. -/
def conjOrbitMap (H : Subgroup G) (hc : ∀ a ∈ H, ∀ c ∈ H, a * c = c * a) :
    LeftQuotient H × H → G := fun z =>
  descend H (fun x => x⁻¹ * (z.2 : G) * x) (by
    intro a g
    have e : (a : G)⁻¹ * (z.2 : G) * a = z.2 := by
      rw [hc _ (H.inv_mem a.2) _ z.2.2, inv_mul_cancel_right]
    calc ((a : G) * g)⁻¹ * z.2 * (a * g) = g⁻¹ * ((a : G)⁻¹ * z.2 * a) * g := by group
      _ = g⁻¹ * z.2 * g := by rw [e]) z.1

@[simp] theorem conjOrbitMap_mk (H : Subgroup G) (hc : ∀ a ∈ H, ∀ c ∈ H, a * c = c * a)
    (x : G) (u : H) : conjOrbitMap H hc (leftQuotientMap H x, u) = x⁻¹ * u * x :=
  rfl

theorem leftQuotientMap_eq_iff {H : Subgroup G} {x y : G} :
    leftQuotientMap H x = leftQuotientMap H y ↔ y * x⁻¹ ∈ H := by
  rw [leftQuotientMap_apply, leftQuotientMap_apply, Quotient.eq, QuotientGroup.rightRel_apply]

theorem continuous_conjOrbitMap (H : Subgroup G) (hc : ∀ a ∈ H, ∀ c ∈ H, a * c = c * a) :
    Continuous (conjOrbitMap H hc) := by
  rw [← ((leftQuotient_isOpenQuotientMap H).prodMap (IsOpenQuotientMap.id (X := H))).continuous_comp_iff]
  exact (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst

end OrbitMap

section OrbitChart

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {d : ℕ}

open QuotientIntegration

namespace IsExpLieAlgebra

variable (h : IsExpLieAlgebra G 𝔤)

/-- The orbit chart `v ↦ (H · exp(-X) g₀, u₀ · exp Y)` on `H \ G × H`, with `X = sliceX b p v`
and `Y = sliceY b p v`. -/
def orbitChart (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤} {H : Subgroup G}
    {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hH : h.IsAbelianLieSubgroup H W) (g₀ : G) (u₀ : H)
    (v : Fin d → ℝ) : LeftQuotient H × H :=
  (leftQuotientMap H (h.expG (-sliceX b p v) * g₀),
    u₀ * ⟨h.expG (sliceY b p v), hH.expG_mem _ (hpW _)⟩)

/-- The conjugation map in the orbit chart is the conjugate of the conjugation chart by `g₀`. -/
theorem conjOrbitMap_orbitChart (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    {H : Subgroup G} {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hH : h.IsAbelianLieSubgroup H W)
    (g₀ : G) (u₀ : H) (v : Fin d → ℝ) :
    conjOrbitMap H hH.mul_comm (h.orbitChart b hpW hH g₀ u₀ v) =
      g₀⁻¹ * h.conjugationChart b p u₀ v * g₀ := by
  simp only [orbitChart, conjOrbitMap_mk, conjugationChart, Subgroup.coe_mul, h.expG_neg]
  group

theorem continuous_orbitChart (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    {H : Subgroup G} {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hH : h.IsAbelianLieSubgroup H W)
    (g₀ : G) (u₀ : H) : Continuous (h.orbitChart b hpW hH g₀ u₀) := by
  have hX : Continuous fun v : Fin d → ℝ => sliceX b p v :=
    (sliceX b p).continuous_of_finiteDimensional
  have hY : Continuous fun v : Fin d → ℝ => sliceY b p v :=
    (sliceY b p).continuous_of_finiteDimensional
  refine Continuous.prodMk ?_ ?_
  · exact (leftQuotient_isOpenQuotientMap H).continuous.comp
      ((h.continuous_expG.comp hX.neg).mul continuous_const)
  · exact continuous_const.mul ((h.continuous_expG.comp hY).subtype_mk _)

omit [FiniteDimensional ℝ 𝔸] in
/-- The translation chart is injective on `V` modulo `H` in the strong sense: if
`exp(Y₁) exp(-X₁) = a · exp(-X₂)` with `a ∈ H` and both points in `V`, then `X₁ = X₂` and
`a = exp(Y₁)`. -/
def HasUniqueDecomposition (b : Module.Basis (Fin d) ℝ 𝔤) (p : 𝔤 →ₗ[ℝ] 𝔤) (H : Subgroup G)
    (V : Set (Fin d → ℝ)) : Prop :=
  ∀ v₁ ∈ V, ∀ v₂ ∈ V, ∀ a ∈ H, h.translationChart b p v₁ = a * h.expG (-sliceX b p v₂) →
    sliceX b p v₁ = sliceX b p v₂ ∧ a = h.expG (sliceY b p v₁)

/-- Small coordinate boxes on which the decomposition `a · exp(-X)` is unique, inside any given
neighbourhood of `0` on which the translation chart is injective. -/
theorem exists_sliceBox_hasUniqueDecomposition (b : Module.Basis (Fin d) ℝ 𝔤)
    {p : 𝔤 →ₗ[ℝ] 𝔤} (hp : ∀ z, p (p z) = p z) {H : Subgroup G} {W : Submodule ℝ 𝔤}
    (hpW : ∀ z, p z ∈ W) (hWp : ∀ z ∈ W, p z = z) (hH : h.IsAbelianLieSubgroup H W)
    {U : Set (Fin d → ℝ)} (hU : U ∈ 𝓝 0) (hinj : InjOn (h.translationChart b p) U) :
    ∃ r r₀ : ℝ, 0 < r ∧ r ≤ r₀ ∧ sliceBox b p r₀ r₀ ⊆ U ∧
      h.HasUniqueDecomposition b p H (sliceBox b p r r₀) := by
  have hφ : Continuous fun z : 𝔤 × 𝔤 => b.equivFun (z.1 + z.2) :=
    (b.equivFun : 𝔤 →ₗ[ℝ] (Fin d → ℝ)).continuous_of_finiteDimensional.comp
      (continuous_fst.add continuous_snd)
  have h1 : (fun z : 𝔤 × 𝔤 => b.equivFun (z.1 + z.2)) ⁻¹' U ∈ 𝓝 (0 : 𝔤 × 𝔤) :=
    hφ.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hbox : sliceBox b p r₀ r₀ ⊆ U := by
    intro v hv
    have hmem : (sliceX b p v, sliceY b p v) ∈ Metric.ball (0 : 𝔤 × 𝔤) r₀ := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt hv.1 hv.2
    have := hball hmem
    simpa only [mem_preimage, sliceX_add_sliceY, LinearEquiv.apply_symm_apply] using this
  obtain ⟨N, hN, hNH⟩ := hH.exists_nhds r₀ hr₀
  have hψ : Continuous fun z : 𝔤 × 𝔤 => h.expG (-z.1) * h.expG z.2 :=
    (h.continuous_expG.comp continuous_fst.neg).mul (h.continuous_expG.comp continuous_snd)
  have h2 : (fun z : 𝔤 × 𝔤 => h.expG (-z.1) * h.expG z.2) ⁻¹' N ∈ 𝓝 (0 : 𝔤 × 𝔤) :=
    hψ.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε, hε, hballN⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨min ε r₀, r₀, lt_min hε hr₀, min_le_right _ _, hbox, ?_⟩
  intro v₁ h₁ v₂ h₂ a ha heq
  refine h.eq_of_translationChart_eq_mul b hp hpW hWp hH.expG_mem (min_le_right _ _)
    (hinj.mono hbox) hNH ?_ h₁ h₂ ha heq
  intro w₁ hw₁ w₂ hw₂
  refine hballN (a := (sliceX b p w₁, sliceX b p w₂)) ?_
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt (hw₁.1.trans_le (min_le_left _ _)) (hw₂.1.trans_le (min_le_left _ _))

omit [CompleteSpace 𝔸] in
/-- The determinant of the left-trivialized Jacobian of a `C¹` map is continuous. -/
theorem continuous_det_leftJacobian (b : Module.Basis (Fin d) ℝ 𝔤) {Ψ : (Fin d → ℝ) → G}
    (hΨ : ContDiff ℝ 1 (fun w => ((Ψ w : 𝔸ˣ) : 𝔸))) :
    Continuous fun v => (leftJacobian b Ψ v).det := by
  have h1 : Continuous fun v => fderiv ℝ (fun w => ((Ψ w : 𝔸ˣ) : 𝔸)) v :=
    hΨ.continuous_fderiv one_ne_zero
  have hΨc : Continuous Ψ := isEmbedding_coe_coe.continuous_iff.2 hΨ.continuous
  have hc : Continuous fun v => ((((Ψ v)⁻¹ : G) : 𝔸ˣ) : 𝔸) :=
    (continuous_val_val G).comp hΨc.inv
  have h2 : Continuous fun v => leftJacobian b Ψ v :=
    continuous_const.clm_comp (continuous_const.clm_comp
      (((ContinuousLinearMap.mul ℝ 𝔸).continuous.comp hc).clm_comp h1))
  exact ContinuousLinearMap.continuous_det.comp h2

/-- **The slice integral over a coset.** Let `V` be a coordinate box on which the
decomposition `a · exp(-X)` is unique, `A ⊆ C '' V` with `C` the orbit chart, and let `f₀` on `G`
vanish off `Θ '' V` and satisfy `f₀ (Θ v) = 1_A(C v) · φ((C v).2)` on `V`. Then, for every coset
`H x`, the `μH`-integral of `u ↦ 1_A(H x, u) φ(u)` equals `∫ f₀(a x g₀⁻¹) dμH(a)`. Here `H`
has measurable multiplication and `μH` is left and right invariant. -/
theorem lintegral_indicator_slice (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    (hp : ∀ z, p (p z) = p z) {H : Subgroup G} {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W)
    (hH : h.IsAbelianLieSubgroup H W) {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hUD : h.HasUniqueDecomposition b p H (sliceBox b p r r₀)) (g₀ : G) (u₀ : H)
    [MeasurableSpace H] [MeasurableMul H] (μH : Measure H) [μH.IsMulLeftInvariant]
    [μH.IsMulRightInvariant]
    {A : Set (LeftQuotient H × H)} (hAs : A ⊆ h.orbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀)
    (φ : H → ℝ≥0∞) {f₀ : G → ℝ≥0∞}
    (hf₀ : ∀ v ∈ sliceBox b p r r₀, f₀ (h.translationChart b p v) =
      A.indicator (fun z => φ z.2) (h.orbitChart b hpW hH g₀ u₀ v))
    (hf₀' : ∀ g ∉ h.translationChart b p '' sliceBox b p r r₀, f₀ g = 0) (x : G) :
    ∫⁻ u, A.indicator (fun z => φ z.2) (leftQuotientMap H x, u) ∂μH =
      ∫⁻ a : H, f₀ ((a : G) * x * g₀⁻¹) ∂μH := by
  set V := sliceBox b p r r₀ with hV
  set Θ := h.translationChart b p with hΘ
  set C := h.orbitChart b hpW hH g₀ u₀ with hC
  have hV0 : (0 : Fin d → ℝ) ∈ V := by
    show ‖sliceX b p 0‖ < r ∧ ‖sliceY b p 0‖ < r₀
    simp [hr, hr₀]
  have hcomb : ∀ v₁ ∈ V, ∀ v₂ ∈ V, b.equivFun (sliceX b p v₁ + sliceY b p v₂) ∈ V :=
    fun v₁ h₁ v₂ h₂ => equivFun_add_mem_sliceBox b hp h₁.1 h₂.2
  have hΘX : ∀ v, Θ (b.equivFun (sliceX b p v + sliceY b p 0)) = h.expG (-sliceX b p v) := by
    intro v
    rw [hΘ, h.translationChart_equivFun_add b hp, map_zero, h.expG_zero, one_mul]
  have hYmem : ∀ v, h.expG (sliceY b p v) ∈ H := fun v => hH.expG_mem _ (hpW _)
  have hCfst : ∀ v, (C v).1 = leftQuotientMap H (h.expG (-sliceX b p v) * g₀) := fun v => rfl
  have hCsnd : ∀ v, (C v).2 = u₀ * ⟨h.expG (sliceY b p v), hYmem v⟩ := fun v => rfl
  by_cases hx : ∃ v₂ ∈ V, x * (h.expG (-sliceX b p v₂) * g₀)⁻¹ ∈ H
  · obtain ⟨v₂, hv₂, hc⟩ := hx
    set c : H := ⟨_, hc⟩ with hcdef
    have hxc : x * g₀⁻¹ = (c : G) * h.expG (-sliceX b p v₂) := by
      show x * g₀⁻¹ = x * (h.expG (-sliceX b p v₂) * g₀)⁻¹ * h.expG (-sliceX b p v₂)
      group
    have hqx : leftQuotientMap H x = leftQuotientMap H (h.expG (-sliceX b p v₂) * g₀) := by
      rw [leftQuotientMap_eq_iff]
      have := H.inv_mem hc
      rwa [mul_inv_rev, inv_inv] at this
    have hR : ∫⁻ a : H, f₀ ((a : G) * x * g₀⁻¹) ∂μH =
        ∫⁻ a : H, f₀ ((a : G) * h.expG (-sliceX b p v₂)) ∂μH := by
      have e : ∀ a : H, (a : G) * x * g₀⁻¹ = ((a * c : H) : G) * h.expG (-sliceX b p v₂) := by
        intro a
        rw [Subgroup.coe_mul, mul_assoc (a : G) (c : G), ← hxc, mul_assoc]
      simp_rw [e]
      exact lintegral_mul_right_eq_self (fun a : H => f₀ ((a : G) * h.expG (-sliceX b p v₂))) c
    have hL : ∫⁻ u, A.indicator (fun z => φ z.2) (leftQuotientMap H x, u) ∂μH =
        ∫⁻ a, A.indicator (fun z => φ z.2) (leftQuotientMap H x, u₀ * a) ∂μH :=
      (lintegral_mul_left_eq_self
        (fun u => A.indicator (fun z => φ z.2) (leftQuotientMap H x, u)) u₀).symm
    rw [hL, hR]
    congr 1
    funext a
    by_cases ha : (a : G) * h.expG (-sliceX b p v₂) ∈ Θ '' V
    · obtain ⟨v₁, hv₁, hΘv₁⟩ := ha
      obtain ⟨hX, ha'⟩ := hUD v₁ hv₁ v₂ hv₂ a a.2 hΘv₁
      have hz : C v₁ = (leftQuotientMap H x, u₀ * a) :=
        Prod.ext_iff.2 ⟨by rw [hCfst, hX, ← hqx],
          by rw [hCsnd]; exact congrArg (u₀ * ·) (Subtype.ext ha'.symm)⟩
      rw [← hΘv₁, hf₀ v₁ hv₁, hz]
    · rw [hf₀' _ ha, indicator_of_notMem]
      intro hmem
      obtain ⟨v, hv, hCv⟩ := hAs hmem
      apply ha
      have h1 : leftQuotientMap H (h.expG (-sliceX b p v) * g₀) = leftQuotientMap H x := by
        rw [← hCfst, hCv]
      have h2 : u₀ * ⟨h.expG (sliceY b p v), hYmem v⟩ = u₀ * a := by
        rw [← hCsnd, hCv]
      have ha2 : (a : G) = h.expG (sliceY b p v) :=
        (congrArg Subtype.val (mul_left_cancel h2)).symm
      rw [hqx, leftQuotientMap_eq_iff] at h1
      have hc' : h.expG (-sliceX b p v₂) * (h.expG (-sliceX b p v))⁻¹ ∈ H := by
        have e : h.expG (-sliceX b p v₂) * g₀ * (h.expG (-sliceX b p v) * g₀)⁻¹ =
            h.expG (-sliceX b p v₂) * (h.expG (-sliceX b p v))⁻¹ := by group
        rwa [e] at h1
      have key := hUD _ (hcomb v₂ hv₂ 0 hV0) v hv _ hc' (by simp only [hΘ] at hΘX; rw [hΘX]; group)
      rw [sliceX_equivFun_add b (proj_sliceX b hp v₂) (proj_sliceY b hp 0)] at key
      refine ⟨v, hv, ?_⟩
      rw [hΘ, translationChart, ha2, key.1]
  · simp only [not_exists, not_and] at hx
    have hL : ∀ u, A.indicator (fun z => φ z.2) (leftQuotientMap H x, u) = 0 := by
      intro u
      apply indicator_of_notMem
      intro hmem
      obtain ⟨v, hv, hCv⟩ := hAs hmem
      apply hx v hv
      have h1 : leftQuotientMap H (h.expG (-sliceX b p v) * g₀) = leftQuotientMap H x := by
        rw [← hCfst, hCv]
      rwa [leftQuotientMap_eq_iff] at h1
    have hR : ∀ a : H, f₀ ((a : G) * x * g₀⁻¹) = 0 := by
      intro a
      apply hf₀'
      rintro ⟨v, hv, hΘv⟩
      apply hx v hv
      have e : h.expG (sliceY b p v) * h.expG (-sliceX b p v) = (a : G) * x * g₀⁻¹ := hΘv
      have e2 : x * (h.expG (-sliceX b p v) * g₀)⁻¹ = (a : G)⁻¹ * h.expG (sliceY b p v) := by
        calc x * (h.expG (-sliceX b p v) * g₀)⁻¹
            = (a : G)⁻¹ * ((a : G) * x * g₀⁻¹) * (h.expG (-sliceX b p v))⁻¹ := by group
          _ = (a : G)⁻¹ * (h.expG (sliceY b p v) * h.expG (-sliceX b p v)) *
                (h.expG (-sliceX b p v))⁻¹ := by rw [e]
          _ = (a : G)⁻¹ * h.expG (sliceY b p v) := by group
      rw [e2]
      exact H.mul_mem (H.inv_mem a.2) (hYmem v)
    simp only [hL, hR, lintegral_zero]

end IsExpLieAlgebra

end OrbitChart

section ChartDensity

variable {d : ℕ} {M : Type*} [MeasurableSpace M] {μ : Measure M} {Ψ : (Fin d → ℝ) → M}
  {V : Set (Fin d → ℝ)} {δ : (Fin d → ℝ) → ℝ}

/-- On an injectivity domain, a chart density identifies the restriction of `μ` to the image
with the pushforward of the weighted coordinate measure. -/
theorem IsChartDensity.restrict_image_eq_map (hΨ : IsChartDensity μ Ψ V δ)
    (hV : MeasurableSet V) (hinj : InjOn Ψ V) (hm : Measurable Ψ) :
    μ.restrict (Ψ '' V) =
      ((volume.restrict V).withDensity fun v => ENNReal.ofReal (δ v)).map Ψ := by
  ext T hT
  rw [Measure.restrict_apply hT, Measure.map_apply hm hT, withDensity_apply _ (hm hT),
    Measure.restrict_restrict (hm hT), inter_comm, ← image_inter_preimage, inter_comm]
  exact hΨ _ inter_subset_right ((hm hT).inter hV) (hinj.mono inter_subset_right)

end ChartDensity

section Extension

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- A measurable function on a coordinate domain transfers, through a local homeomorphism, to a
measurable function on `M` vanishing off the image. -/
theorem exists_measurable_comp_eq (e : OpenPartialHomeomorph (Fin d → ℝ) M)
    {V : Set (Fin d → ℝ)} (hV : IsOpen V) (hVs : V ⊆ e.source) {F : (Fin d → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∃ f₀ : M → ℝ≥0∞, Measurable f₀ ∧ (∀ v ∈ V, f₀ (e v) = F v) ∧ ∀ x ∉ e '' V, f₀ x = 0 := by
  classical
  have hO : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV hVs
  have hOt : e '' V ⊆ e.target := by
    rintro _ ⟨v, hv, rfl⟩
    exact e.map_source (hVs hv)
  refine ⟨(e '' V).indicator (F ∘ e.symm), ?_, ?_, ?_⟩
  · refine measurable_of_restrict_of_restrict_compl hO.measurableSet ?_ ?_
    · have he : (e '' V).domRestrict ((e '' V).indicator (F ∘ e.symm)) =
          F ∘ (e '' V).domRestrict e.symm := by
        funext x
        exact indicator_of_mem x.2 (F ∘ e.symm)
      rw [he]
      exact hF.comp (e.continuousOn_symm.mono hOt).domRestrict.measurable
    · have he : (e '' V)ᶜ.domRestrict ((e '' V).indicator (F ∘ e.symm)) = fun _ => 0 := by
        funext x
        exact indicator_of_notMem x.2 (F ∘ e.symm)
      rw [he]
      exact measurable_const
  · intro v hv
    rw [indicator_of_mem (mem_image_of_mem _ hv), Function.comp_apply, e.left_inv (hVs hv)]
  · intro x hx
    exact indicator_of_notMem hx _

end Extension

section OrbitPushforward

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {d : ℕ}

open QuotientIntegration

open Classical in
/-- The determinant of the map induced by `T` on `𝔤 / W`, or `0` when `T` does not preserve
`W`. -/
def transverseDet (W : Submodule ℝ 𝔤) (T : 𝔤 →ₗ[ℝ] 𝔤) : ℝ :=
  if hT : W ≤ W.comap T then LinearMap.det (W.mapQ W T hT) else 0

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem transverseDet_eq (W : Submodule ℝ 𝔤) (T : 𝔤 →ₗ[ℝ] 𝔤) (hT : W ≤ W.comap T) :
    transverseDet W T = LinearMap.det (W.mapQ W T hT) := by
  simp [transverseDet, hT]

namespace IsExpLieAlgebra

variable (h : IsExpLieAlgebra G 𝔤)

/-- The Weyl denominator `D(u)`: the determinant of the map induced on `𝔤 / W` by
`1 - Ad(u⁻¹)` when this map sends `W` into itself, and `0` otherwise. For `u` in a subgroup `H`
with `h.IsAbelianLieSubgroup H W` the map does preserve `W` (`weylDenominator_eq_of_mem`). -/
def weylDenominator (W : Submodule ℝ 𝔤) (u : G) : ℝ :=
  transverseDet W (LinearMap.id - (h.adjoint u⁻¹).toLinearMap)

/-- The image of a slice box under the orbit chart is a product. -/
theorem orbitChart_image (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    (hp : ∀ z, p (p z) = p z) {H : Subgroup G} {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W)
    (hH : h.IsAbelianLieSubgroup H W) {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hUD : h.HasUniqueDecomposition b p H (sliceBox b p r r₀)) (g₀ : G) (u₀ : H) :
    h.orbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀ =
      (leftQuotientMap H '' ((· * g₀) '' (h.translationChart b p '' sliceBox b p r r₀))) ×ˢ
        ((u₀ * ·) '' (Subtype.val ⁻¹' (h.translationChart b p '' sliceBox b p r r₀))) := by
  set V := sliceBox b p r r₀ with hV
  set Θ := h.translationChart b p with hΘ
  have hV0 : (0 : Fin d → ℝ) ∈ V := by
    show ‖sliceX b p 0‖ < r ∧ ‖sliceY b p 0‖ < r₀
    simp [hr, hr₀]
  have hcomb : ∀ v₁ ∈ V, ∀ v₂ ∈ V, b.equivFun (sliceX b p v₁ + sliceY b p v₂) ∈ V :=
    fun v₁ h₁ v₂ h₂ => equivFun_add_mem_sliceBox b hp h₁.1 h₂.2
  have hYmem : ∀ v, h.expG (sliceY b p v) ∈ H := fun v => hH.expG_mem _ (hpW _)
  have hΘX : ∀ v, Θ (b.equivFun (sliceX b p v + sliceY b p 0)) = h.expG (-sliceX b p v) := by
    intro v
    rw [hΘ, h.translationChart_equivFun_add b hp, map_zero, h.expG_zero, one_mul]
  have hΘY : ∀ v, Θ (b.equivFun (sliceX b p 0 + sliceY b p v)) = h.expG (sliceY b p v) := by
    intro v
    rw [hΘ, h.translationChart_equivFun_add b hp, map_zero, neg_zero, h.expG_zero, mul_one]
  have hq : ∀ v, leftQuotientMap H (Θ v * g₀) =
      leftQuotientMap H (h.expG (-sliceX b p v) * g₀) := by
    intro v
    rw [leftQuotientMap_eq_iff]
    have e : h.expG (-sliceX b p v) * g₀ * (Θ v * g₀)⁻¹ = (h.expG (sliceY b p v))⁻¹ := by
      rw [hΘ, translationChart]
      group
    rw [e]
    exact H.inv_mem (hYmem v)
  ext ⟨q, a⟩
  constructor
  · rintro ⟨v, hv, hCv⟩
    have h1 : leftQuotientMap H (h.expG (-sliceX b p v) * g₀) = q := congrArg Prod.fst hCv
    have h2 : u₀ * ⟨h.expG (sliceY b p v), hYmem v⟩ = a := congrArg Prod.snd hCv
    refine ⟨⟨_, ⟨_, ⟨b.equivFun (sliceX b p v + sliceY b p 0), hcomb v hv 0 hV0, rfl⟩, rfl⟩,
      ?_⟩, ⟨⟨h.expG (sliceY b p v), hYmem v⟩, ?_, h2⟩⟩
    · rw [← h1, hq, sliceX_equivFun_add b (proj_sliceX b hp v) (proj_sliceY b hp 0)]
    · exact ⟨_, hcomb 0 hV0 v hv, hΘY v⟩
  · rintro ⟨⟨_, ⟨_, ⟨v₁, hv₁, rfl⟩, rfl⟩, hq₁⟩, ⟨a', ⟨v₂, hv₂, hv₂a⟩, ha'⟩⟩
    have key := hUD v₂ hv₂ 0 hV0 (a' : G) a'.2
      (by rw [map_zero, neg_zero, h.expG_zero, mul_one]; exact hv₂a)
    refine ⟨b.equivFun (sliceX b p v₁ + sliceY b p v₂), hcomb v₁ hv₁ v₂ hv₂, ?_⟩
    refine Prod.ext ?_ ?_
    · show leftQuotientMap H (h.expG (-sliceX b p (b.equivFun (sliceX b p v₁ + sliceY b p v₂))) *
        g₀) = q
      rw [sliceX_equivFun_add b (proj_sliceX b hp v₁) (proj_sliceY b hp v₂)]
      exact (hq v₁).symm.trans hq₁
    · show u₀ * ⟨h.expG (sliceY b p (b.equivFun (sliceX b p v₁ + sliceY b p v₂))), _⟩ = a
      refine Eq.trans ?_ ha'
      show u₀ * _ = u₀ * a'
      congr 1
      exact Subtype.ext (by
        show h.expG (sliceY b p (b.equivFun (sliceX b p v₁ + sliceY b p v₂))) = (a' : G)
        rw [sliceY_equivFun_add b (proj_sliceX b hp v₁) (proj_sliceY b hp v₂)]
        exact key.2.symm)

/-- The image of a slice box under the orbit chart is open when its image under the translation
chart is open. -/
theorem isOpen_orbitChart_image (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    (hp : ∀ z, p (p z) = p z) {H : Subgroup G} {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W)
    (hH : h.IsAbelianLieSubgroup H W) {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hUD : h.HasUniqueDecomposition b p H (sliceBox b p r r₀)) (g₀ : G) (u₀ : H)
    (hO : IsOpen (h.translationChart b p '' sliceBox b p r r₀)) :
    IsOpen (h.orbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀) := by
  rw [h.orbitChart_image b hp hpW hH hr hr₀ hUD]
  exact ((leftQuotient_isOpenQuotientMap H).isOpenMap _ (isOpenMap_mul_right g₀ _ hO)).prod
    (isOpenMap_mul_left u₀ _ (hO.preimage continuous_subtype_val))

/-- For `u ∈ H`, `1 - Ad(u⁻¹)` preserves `W`, since `Ad(u⁻¹)` fixes `W` pointwise. -/
theorem le_comap_of_mem {H : Subgroup G} {W : Submodule ℝ 𝔤} (hH : h.IsAbelianLieSubgroup H W)
    {u : G} (hu : u ∈ H) :
    W ≤ W.comap (LinearMap.id - (h.adjoint u⁻¹).toLinearMap) := by
  intro Y hY
  rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    hH.adjoint_eq _ (H.inv_mem hu) Y hY, sub_self]
  exact W.zero_mem

theorem weylDenominator_eq_of_mem {H : Subgroup G} {W : Submodule ℝ 𝔤}
    (hH : h.IsAbelianLieSubgroup H W) {u : G} (hu : u ∈ H) :
    h.weylDenominator W u =
      LinearMap.det (W.mapQ W _ (h.le_comap_of_mem hH hu)) :=
  transverseDet_eq W _ _

/-- The Jacobian of the conjugation chart is the Weyl denominator at `u₀ exp Y` times that of the
translation chart. -/
theorem det_leftJacobian_conjugationChart_eq (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    {H : Subgroup G} {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hWp : ∀ z ∈ W, p z = z)
    (hH : h.IsAbelianLieSubgroup H W) (u₀ : H) (v : Fin d → ℝ) :
    (leftJacobian b (h.conjugationChart b p u₀) v).det =
      h.weylDenominator W ((u₀ : G) * h.expG (sliceY b p v)) *
        (leftJacobian b (h.translationChart b p) v).det := by
  have hmem : (u₀ : G) * h.expG (sliceY b p v) ∈ H := H.mul_mem u₀.2 (hH.expG_mem _ (hpW _))
  rw [h.det_leftJacobian_conjugationChart b hpW hWp hH.commute (u₀ : G) v
    (h.le_comap_of_mem hH hmem), h.weylDenominator_eq_of_mem hH hmem]

/-- The image under the conjugation map of a set of points of the orbit chart is the conjugate
by `g₀` of the image under the conjugation chart of its coordinates. -/
theorem image_conjOrbitMap_eq (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
    {H : Subgroup G} {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hH : h.IsAbelianLieSubgroup H W)
    (g₀ : G) (u₀ : H) {V : Set (Fin d → ℝ)} {A : Set (LeftQuotient H × H)}
    (hAs : A ⊆ h.orbitChart b hpW hH g₀ u₀ '' V) :
    conjOrbitMap H hH.mul_comm '' A = (fun g => g₀ * g * g₀⁻¹) ⁻¹'
      (h.conjugationChart b p u₀ '' (h.orbitChart b hpW hH g₀ u₀ ⁻¹' A ∩ V)) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hAs hz
    refine ⟨v, ⟨hz, hv⟩, ?_⟩
    show _ = g₀ * conjOrbitMap H hH.mul_comm (h.orbitChart b hpW hH g₀ u₀ v) * g₀⁻¹
    rw [h.conjOrbitMap_orbitChart]
    group
  · rintro ⟨v, ⟨hvA, -⟩, hx⟩
    refine ⟨_, hvA, ?_⟩
    rw [h.conjOrbitMap_orbitChart, hx]
    group

section Measures

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  (μH : Measure H) [SFinite μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts μH]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)] (ν : Measure (LeftQuotient H))

/-- **The measure of a set in the orbit chart.** On a slice box with unique decomposition, where
the translation and conjugation charts have Haar densities `κ |det L|`, the translation chart is a
local homeomorphism with nonvanishing Jacobian and the conjugation chart is injective, every
measurable set `A` in the image of the orbit chart has
`(ν ⊗ |D| μH)(A) = μG (conjOrbitMap '' A)`. -/
theorem measure_conjOrbitMap_image (hHc : IsClosed (H : Set G)) (hν : IsCompatible H μG μH ν)
    (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤} (hp : ∀ z, p (p z) = p z)
    {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hWp : ∀ z ∈ W, p z = z)
    (hH : h.IsAbelianLieSubgroup H W) {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hUD : h.HasUniqueDecomposition b p H (sliceBox b p r r₀)) (g₀ : G) (u₀ : H)
    {κ : ℝ} (hκ : 0 ≤ κ) (eΘ : OpenPartialHomeomorph (Fin d → ℝ) G)
    (hVe : sliceBox b p r r₀ ⊆ eΘ.source) (hΘe : EqOn eΘ (h.translationChart b p) eΘ.source)
    (hΘdet : ∀ v ∈ sliceBox b p r r₀, (leftJacobian b (h.translationChart b p) v).det ≠ 0)
    (hΘd : IsChartDensity μG (h.translationChart b p) (sliceBox b p r r₀)
      (fun v => κ * |(leftJacobian b (h.translationChart b p) v).det|))
    (hΨd : IsChartDensity μG (h.conjugationChart b p u₀) (sliceBox b p r r₀)
      (fun v => κ * |(leftJacobian b (h.conjugationChart b p u₀) v).det|))
    (hΨinj : InjOn (h.conjugationChart b p u₀) (sliceBox b p r r₀))
    {A : Set (LeftQuotient H × H)} (hA : MeasurableSet A)
    (hAs : A ⊆ h.orbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀) :
    ν.prod (μH.withDensity fun u => ENNReal.ofReal |h.weylDenominator W u|) A =
      μG (conjOrbitMap H hH.mul_comm '' A) := by
  set V := sliceBox b p r r₀ with hV
  set Θ := h.translationChart b p with hΘ
  set Ψ := h.conjugationChart b p (u₀ : G) with hΨ
  set C := h.orbitChart b hpW hH g₀ u₀ with hC
  set φ : H → ℝ≥0∞ := fun u => ENNReal.ofReal |h.weylDenominator W u| with hφ
  have hVo : IsOpen V := isOpen_sliceBox b (p := p) r r₀
  have hCc : Continuous C := h.continuous_orbitChart b hpW hH g₀ u₀
  have hCm : Measurable C :=
    (continuous_fst.comp hCc).measurable.prodMk (continuous_snd.comp hCc).measurable
  have hΘval : ContDiff ℝ 1 (fun w => (((Θ w : G) : 𝔸ˣ) : 𝔸)) :=
    h.contDiff_val_translationChart b p
  have hΨval : ContDiff ℝ 1 (fun w => (((Ψ w : G) : 𝔸ˣ) : 𝔸)) :=
    h.contDiff_val_conjugationChart b p _
  have hΘm : Measurable Θ := (isEmbedding_coe_coe.continuous_iff.2 hΘval.continuous).measurable
  have hdΘ : Continuous fun v => (leftJacobian b Θ v).det := continuous_det_leftJacobian b hΘval
  have hdΨ : Continuous fun v => (leftJacobian b Ψ v).det := continuous_det_leftJacobian b hΨval
  have hΘinj : InjOn Θ V := (eΘ.injOn.mono hVe).congr (hΘe.mono hVe)
  -- the integrand in coordinates
  set F : (Fin d → ℝ) → ℝ≥0∞ := (C ⁻¹' A).indicator fun v =>
    ENNReal.ofReal (|(leftJacobian b Ψ v).det| / |(leftJacobian b Θ v).det|) with hF
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((continuous_abs.comp hdΨ).measurable.div
      (continuous_abs.comp hdΘ).measurable)).indicator (hCm hA)
  have hratio : ∀ v ∈ V, ENNReal.ofReal (|(leftJacobian b Ψ v).det| /
      |(leftJacobian b Θ v).det|) = φ (C v).2 := by
    intro v hv
    have hne : |(leftJacobian b Θ v).det| ≠ 0 := abs_ne_zero.2 (hΘdet v hv)
    rw [hΨ, h.det_leftJacobian_conjugationChart_eq b hpW hWp hH u₀ v, abs_mul,
      mul_div_assoc, div_self hne, mul_one]
    rfl
  obtain ⟨f₀, hf₀m, hf₀, hf₀'⟩ := exists_measurable_comp_eq eΘ hVo hVe hFm
  have hΘV : eΘ '' V = Θ '' V := (hΘe.mono hVe).image_eq
  have hf₀Θ : ∀ v ∈ V, f₀ (Θ v) = A.indicator (fun z => φ z.2) (C v) := by
    intro v hv
    rw [← hΘe (hVe hv), hf₀ v hv, hF]
    by_cases hvA : C v ∈ A
    · rw [indicator_of_mem (show v ∈ C ⁻¹' A from hvA), indicator_of_mem hvA, hratio v hv]
    · rw [indicator_of_notMem (show v ∉ C ⁻¹' A from hvA), indicator_of_notMem hvA]
  have hf₀Θ' : ∀ g ∉ Θ '' V, f₀ g = 0 := fun g hg => hf₀' g (by rwa [hΘV])
  -- the fibre integrals
  have hfib : ∀ q, (μH.withDensity φ) (Prod.mk q ⁻¹' A) =
      ∫⁻ y, f₀ (y * g₀⁻¹) ∂orbitKernel H hHc μH q := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [withDensity_apply _ (measurable_prodMk_left hA), orbitKernel_mk,
        lintegral_map (f := fun y => f₀ (y * g₀⁻¹)) (hf₀m.comp (measurable_mul_const _))
          (continuous_subtype_val.mul_const x).measurable,
        ← lintegral_indicator (measurable_prodMk_left hA)]
      have := h.lintegral_indicator_slice b hp hpW hH hr hr₀ hUD g₀ u₀ μH hAs φ hf₀Θ hf₀Θ' x
      rw [leftQuotientMap_apply] at this
      exact this
  rw [Measure.prod_apply hA]
  simp_rw [hfib]
  rw [lintegral_orbitKernel H hHc μH μG ν hν (fun y => f₀ (y * g₀⁻¹))
      (hf₀m.comp (measurable_mul_const _)),
    lintegral_mul_right_eq_self f₀ g₀⁻¹]
  -- integrate in coordinates
  have hsupp : ∫⁻ y, f₀ y ∂μG = ∫⁻ y in Θ '' V, f₀ y ∂μG := by
    rw [← lintegral_indicator (hΘV ▸ eΘ.isOpen_image_of_subset_source hVo hVe).measurableSet]
    congr 1
    funext y
    by_cases hy : y ∈ Θ '' V
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hf₀Θ' y hy]
  have hδm : Measurable fun v => ENNReal.ofReal (κ * |(leftJacobian b Θ v).det|) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (continuous_abs.comp hdΘ).measurable)
  rw [hsupp, hΘd.restrict_image_eq_map hVo.measurableSet hΘinj hΘm, lintegral_map hf₀m hΘm,
    lintegral_withDensity_eq_lintegral_mul _ hδm (g := fun v => f₀ (Θ v)) (hf₀m.comp hΘm)]
  have hint : ∀ v ∈ V, ((fun v => ENNReal.ofReal (κ * |(leftJacobian b Θ v).det|)) *
      fun v => f₀ (Θ v)) v = (C ⁻¹' A).indicator
        (fun v => ENNReal.ofReal (κ * |(leftJacobian b Ψ v).det|)) v := by
    intro v hv
    have hne : |(leftJacobian b Θ v).det| ≠ 0 := abs_ne_zero.2 (hΘdet v hv)
    simp only [Pi.mul_apply]
    rw [← hΘe (hVe hv), hf₀ v hv, hF]
    by_cases hvA : v ∈ C ⁻¹' A
    · rw [indicator_of_mem hvA, indicator_of_mem hvA, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · rw [indicator_of_notMem hvA, indicator_of_notMem hvA, mul_zero]
  rw [setLIntegral_congr_fun hVo.measurableSet hint, lintegral_indicator (hCm hA),
    Measure.restrict_restrict (hCm hA),
    ← hΨd _ inter_subset_right ((hCm hA).inter hVo.measurableSet) (hΨinj.mono inter_subset_right),
    h.image_conjOrbitMap_eq b hpW hH g₀ u₀ hAs]
  set S := Ψ '' (C ⁻¹' A ∩ V)
  calc μG S = μG ((fun g => g * g₀⁻¹) ⁻¹' S) := (measure_preimage_mul_right μG g₀⁻¹ S).symm
    _ = μG ((fun g => g₀ * g) ⁻¹' ((fun g => g * g₀⁻¹) ⁻¹' S)) :=
      (measure_preimage_mul μG g₀ _).symm

/-- **Local pushforward of the conjugation map.** Let `H` be a closed commutative subgroup of `G`
with Lie algebra `W` in the sense of `IsAbelianLieSubgroup`, let `p` be a projection of `𝔤` onto
`W`, let `μG` be a bi-invariant Haar measure on `G`, let `μH` be a bi-invariant s-finite measure
on `H` that is finite on compact sets, let `ν` be compatible with `μG` and `μH`, and let `u₀ ∈ H`
have nonzero
Weyl denominator `D(u₀) = det (1 - Ad(u₀⁻¹))` on `𝔤 / W`. Then every point `(H g₀, u₀)` has an
open neighbourhood `s` in `H \ G × H` on which `(H x, u) ↦ x⁻¹ u x` is a measurable embedding
pushing `ν ⊗ |D| μH` forward to the restriction of `μG` to its image. -/
theorem exists_conjOrbitMap_pushforward [BorelSpace (LeftQuotient H × H)]
    (hHc : IsClosed (H : Set G)) (hν : IsCompatible H μG μH ν)
    (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤} (hp : ∀ z, p (p z) = p z)
    {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hWp : ∀ z ∈ W, p z = z)
    (hH : h.IsAbelianLieSubgroup H W) (g₀ : G) (u₀ : H) (hu₀ : h.weylDenominator W u₀ ≠ 0) :
    ∃ s : Set (LeftQuotient H × H), (leftQuotientMap H g₀, u₀) ∈ s ∧ IsOpen s ∧
      MeasurableEmbedding (fun z : s => conjOrbitMap H hH.mul_comm z) ∧
      ((ν.prod (μH.withDensity fun u => ENNReal.ofReal |h.weylDenominator W u|)).restrict s).map
        (conjOrbitMap H hH.mul_comm) = μG.restrict (conjOrbitMap H hH.mul_comm '' s) := by
  set Θ := h.translationChart b p with hΘ
  set Ψ := h.conjugationChart b p (u₀ : G) with hΨ
  set C := h.orbitChart b hpW hH g₀ u₀ with hC
  set Φ := conjOrbitMap H hH.mul_comm with hΦ
  have hΘval : ContDiff ℝ 1 (fun w => (((Θ w : G) : 𝔸ˣ) : 𝔸)) :=
    h.contDiff_val_translationChart b p
  have hΨval : ContDiff ℝ 1 (fun w => (((Ψ w : G) : 𝔸ˣ) : 𝔸)) :=
    h.contDiff_val_conjugationChart b p _
  have hΘ0 : (leftJacobian b Θ 0).det ≠ 0 := h.det_leftJacobian_translationChart_zero b hp
  have hΨ0 : (leftJacobian b Ψ 0).det ≠ 0 := by
    have h1 : (leftJacobian b Ψ 0).det = h.weylDenominator W u₀ * (leftJacobian b Θ 0).det := by
      have := h.det_leftJacobian_conjugationChart_eq b hpW hWp hH u₀ 0
      rwa [map_zero, h.expG_zero, mul_one] at this
    rw [h1]
    exact mul_ne_zero hu₀ hΘ0
  obtain ⟨eΘ, h0Θ, hΘe⟩ := h.exists_openPartialHomeomorph_of_det_ne_zero b hΘval hΘ0
  obtain ⟨eΨ, h0Ψ, hΨe⟩ := h.exists_openPartialHomeomorph_of_det_ne_zero b hΨval hΨ0
  obtain ⟨κ, hκ, hchart⟩ := h.exists_isChartDensity_leftJacobian μG b
  obtain ⟨VΘ, -, hVΘo, h0VΘ, hΘd⟩ := hchart Θ univ isOpen_univ hΘval.contDiffOn 0 trivial
  obtain ⟨VΨ, -, hVΨo, h0VΨ, hΨd⟩ := hchart Ψ univ isOpen_univ hΨval.contDiffOn 0 trivial
  have hdΘ : Continuous fun v => (leftJacobian b Θ v).det := continuous_det_leftJacobian b hΘval
  set U := eΘ.source ∩ eΨ.source ∩ VΘ ∩ VΨ ∩ {v | (leftJacobian b Θ v).det ≠ 0} with hU
  have hUo : IsOpen U :=
    (((eΘ.open_source.inter eΨ.open_source).inter hVΘo).inter hVΨo).inter
      (isOpen_ne_fun hdΘ continuous_const)
  have h0U : (0 : Fin d → ℝ) ∈ U := ⟨⟨⟨⟨h0Θ, h0Ψ⟩, h0VΘ⟩, h0VΨ⟩, hΘ0⟩
  have hinjΘ : InjOn Θ U :=
    (eΘ.injOn.mono fun v hv => hv.1.1.1.1).congr (hΘe.mono fun v hv => hv.1.1.1.1)
  obtain ⟨r, r₀, hr, hrr, hbox, hUD⟩ :=
    h.exists_sliceBox_hasUniqueDecomposition b hp hpW hWp hH (hUo.mem_nhds h0U) hinjΘ
  have hr₀ : 0 < r₀ := hr.trans_le hrr
  set V := sliceBox b p r r₀ with hV
  have hVU : V ⊆ U := fun v hv => hbox ⟨hv.1.trans_le hrr, hv.2⟩
  have hVo : IsOpen V := isOpen_sliceBox b (p := p) r r₀
  have hV0 : (0 : Fin d → ℝ) ∈ V := by
    show ‖sliceX b p 0‖ < r ∧ ‖sliceY b p 0‖ < r₀
    simp [hr, hr₀]
  have hVΘ : V ⊆ eΘ.source := fun v hv => (hVU hv).1.1.1.1
  have hVΨ : V ⊆ eΨ.source := fun v hv => (hVU hv).1.1.1.2
  have hΨinj : InjOn Ψ V := (eΨ.injOn.mono hVΨ).congr (hΨe.mono hVΨ)
  have hCc : Continuous C := h.continuous_orbitChart b hpW hH g₀ u₀
  have hΦc : Continuous Φ := continuous_conjOrbitMap H hH.mul_comm
  have hΘVo : IsOpen (Θ '' V) := by
    rw [← (hΘe.mono hVΘ).image_eq]
    exact eΘ.isOpen_image_of_subset_source hVo hVΘ
  have hso : IsOpen (C '' V) := h.isOpen_orbitChart_image b hp hpW hH hr hr₀ hUD g₀ u₀ hΘVo
  have hΦC : ∀ v, Φ (C v) = g₀⁻¹ * Ψ v * g₀ := fun v => h.conjOrbitMap_orbitChart b hpW hH g₀ u₀ v
  -- images of open subsets of the patch are open
  have himage : ∀ O, IsOpen O → IsOpen (Φ '' (C '' V ∩ O)) := by
    intro O hO
    have hIm : Φ '' (C '' V ∩ O) =
        (fun g => g₀ * g * g₀⁻¹) ⁻¹' (Ψ '' (C ⁻¹' (C '' V ∩ O) ∩ V)) :=
      h.image_conjOrbitMap_eq b hpW hH g₀ u₀ inter_subset_left
    have he : C ⁻¹' (C '' V ∩ O) ∩ V = C ⁻¹' O ∩ V := by
      ext v
      exact ⟨fun hv => ⟨hv.1.2, hv.2⟩, fun hv => ⟨⟨mem_image_of_mem C hv.2, hv.1⟩, hv.2⟩⟩
    rw [hIm, he, ← (hΨe.mono (inter_subset_right.trans hVΨ)).image_eq]
    exact (eΨ.isOpen_image_of_subset_source ((hO.preimage hCc).inter hVo)
      (inter_subset_right.trans hVΨ)).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  refine ⟨C '' V, ⟨0, hV0, ?_⟩, hso, ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · show leftQuotientMap H (h.expG (-sliceX b p 0) * g₀) = leftQuotientMap H g₀
      rw [map_zero, neg_zero, h.expG_zero, one_mul]
    · show u₀ * ⟨h.expG (sliceY b p 0), _⟩ = u₀
      refine mul_eq_left.2 (Subtype.ext ?_)
      show h.expG (sliceY b p 0) = 1
      rw [map_zero, h.expG_zero]
  · refine (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hΦc.comp continuous_subtype_val) ?_ ?_).measurableEmbedding
    · rintro ⟨_, v₁, hv₁, rfl⟩ ⟨_, v₂, hv₂, rfl⟩ heq
      have heq' : Φ (C v₁) = Φ (C v₂) := heq
      rw [hΦC, hΦC] at heq'
      exact Subtype.ext (congrArg C (hΨinj hv₁ hv₂ (mul_left_cancel (mul_right_cancel heq'))))
    · intro O hO
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      have he : (Φ ∘ Subtype.val) '' (Subtype.val ⁻¹' O' : Set (C '' V)) =
          Φ '' (C '' V ∩ O') := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, ⟨z.2, hz⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
          exact ⟨⟨z, hz⟩, hz', rfl⟩
      rw [he]
      exact himage O' hO'
  · ext T hT
    rw [Measure.map_apply hΦc.measurable hT, Measure.restrict_apply (hΦc.measurable hT),
      Measure.restrict_apply hT]
    refine (h.measure_conjOrbitMap_image μG μH ν hHc hν b hp hpW hWp hH hr hr₀ hUD g₀ u₀ hκ.le
      eΘ hVΘ hΘe (fun v hv => (hVU hv).2) (hΘd.mono fun v hv => (hVU hv).1.1.2)
      (hΨd.mono fun v hv => (hVU hv).1.2) hΨinj (A := Φ ⁻¹' T ∩ C '' V)
      ((hΦc.measurable hT).inter hso.measurableSet) inter_subset_right).trans ?_
    have hs : Φ '' (Φ ⁻¹' T ∩ C '' V) = T ∩ Φ '' (C '' V) := by
      rw [inter_comm, image_inter_preimage, inter_comm]
    exact congrArg μG hs

end Measures

end IsExpLieAlgebra

end OrbitPushforward

section WeylFormula

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {d : ℕ}

open QuotientIntegration

namespace IsExpLieAlgebra

variable (h : IsExpLieAlgebra G 𝔤)

/-- The Weyl denominator `u ↦ det (1 - Ad(u⁻¹))` on `𝔤 / W` is continuous on `H`. -/
theorem continuous_weylDenominator {H : Subgroup G} {W : Submodule ℝ 𝔤}
    (hH : h.IsAbelianLieSubgroup H W) :
    Continuous fun u : H => h.weylDenominator W u := by
  classical
  let bq := Module.finBasis ℝ (𝔤 ⧸ W)
  let s : Fin (Module.finrank ℝ (𝔤 ⧸ W)) → 𝔤 := fun j => (W.mkQ_surjective (bq j)).choose
  have hs : ∀ j, W.mkQ (s j) = bq j := fun j => (W.mkQ_surjective (bq j)).choose_spec
  have heq : (fun u : H => h.weylDenominator W u) = fun u : H => Matrix.det (Matrix.of fun i j =>
      (bq.coord i ∘ₗ W.mkQ) (s j - h.adjoint (u : G)⁻¹ (s j))) := by
    funext u
    rw [h.weylDenominator_eq_of_mem hH u.2, ← LinearMap.det_toMatrix bq]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, ← hs j, Matrix.of_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply]
    rfl
  rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  change Continuous fun u : H => (bq.coord i ∘ₗ W.mkQ) (s j - h.adjoint (u : G)⁻¹ (s j))
  refine (LinearMap.continuous_of_finiteDimensional (bq.coord i ∘ₗ W.mkQ)).comp
    (f := fun u : H => s j - h.adjoint (u : G)⁻¹ (s j)) (continuous_const.sub ?_)
  refine continuous_induced_rng.2 ?_
  have hu : Continuous fun u : H => (((u : G)⁻¹ : G) : 𝔸ˣ) :=
    continuous_subtype_val.comp (continuous_subtype_val.inv)
  change Continuous fun u : H => ((((u : G)⁻¹ : G) : 𝔸ˣ) : 𝔸) * ((s j : 𝔤) : 𝔸) *
    (((((u : G)⁻¹ : G) : 𝔸ˣ)⁻¹ : 𝔸ˣ) : 𝔸)
  exact ((Units.continuous_val.comp hu).mul continuous_const).mul
    (Units.continuous_coe_inv.comp hu)

section Measures

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  (μH : Measure H) [SFinite μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts μH]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)] (ν : Measure (LeftQuotient H))

/-- **The Weyl integration formula for a commutative closed subgroup.** Let `H` be a closed
commutative subgroup of `G` with Lie algebra `W`, and let `ν` be the quotient measure on `H \ G`
compatible with `μG` and `μH`. If every element of `G` conjugate to a regular element of `H`
(one with nonzero Weyl denominator `D(u) = det (1 - Ad(u⁻¹))` on `𝔤 / W`) has exactly `m > 0`
preimages `(H x, u)` with `u` regular under `(H x, u) ↦ x⁻¹ u x`, then this map pushes
`ν ⊗ |D| μH` forward to `m` times `μG` restricted to the set of conjugates of regular elements
of `H`. -/
theorem map_conjOrbitMap_eq_smul [BorelSpace (LeftQuotient H × H)]
    (hHc : IsClosed (H : Set G)) (hν : IsCompatible H μG μH ν)
    (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤} (hp : ∀ z, p (p z) = p z)
    {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hWp : ∀ z ∈ W, p z = z)
    (hH : h.IsAbelianLieSubgroup H W) {m : ℕ} (hm : 0 < m)
    (hfiber : ∀ z : LeftQuotient H × H, h.weylDenominator W z.2 ≠ 0 →
      Nat.card {z' : LeftQuotient H × H // h.weylDenominator W z'.2 ≠ 0 ∧
        conjOrbitMap H hH.mul_comm z' = conjOrbitMap H hH.mul_comm z} = m) :
    (ν.prod (μH.withDensity fun u => ENNReal.ofReal |h.weylDenominator W u|)).map
        (conjOrbitMap H hH.mul_comm) =
      (m : ℝ≥0∞) • μG.restrict
        (conjOrbitMap H hH.mul_comm '' {z | h.weylDenominator W z.2 ≠ 0}) := by
  have : SecondCountableTopology (LeftQuotient H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have : SecondCountableTopology (LeftQuotient H × H) := inferInstance
  set Φ := conjOrbitMap H hH.mul_comm with hΦ
  set μH' := μH.withDensity fun u => ENNReal.ofReal |h.weylDenominator W u| with hμH'
  set S : Set (LeftQuotient H × H) := {z | h.weylDenominator W z.2 ≠ 0} with hS
  have hDc : Continuous fun z : LeftQuotient H × H => h.weylDenominator W z.2 :=
    (h.continuous_weylDenominator hH).comp continuous_snd
  have hSo : IsOpen S := isOpen_ne_fun hDc continuous_const
  have hΦm : Measurable Φ := (continuous_conjOrbitMap H hH.mul_comm).measurable
  -- the singular set is null
  have hnull : ν.prod μH' Sᶜ = 0 := by
    have hZ : MeasurableSet {u : H | h.weylDenominator W u = 0} :=
      measurableSet_eq_fun (h.continuous_weylDenominator hH).measurable measurable_const
    have hSc : Sᶜ = univ ×ˢ {u : H | h.weylDenominator W u = 0} := by
      ext z
      simp [hS]
    rw [hSc, Measure.prod_prod, hμH', withDensity_apply _ hZ]
    have : ∫⁻ u in {u : H | h.weylDenominator W u = 0},
        ENNReal.ofReal |h.weylDenominator W u| ∂μH = 0 := by
      rw [setLIntegral_congr_fun hZ (fun u hu => by
        rw [show h.weylDenominator W u = 0 from hu, abs_zero, ENNReal.ofReal_zero])]
      exact lintegral_zero
    rw [this, mul_zero]
  have hres : (ν.prod μH').restrict S = ν.prod μH' :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hnull |>.mono
      fun z hz => by simpa using hz)
  rw [← hres]
  refine Langlands.Analysis.map_restrict_eq_smul_of_locally Φ hΦm _ μG hSo ?_ hm ?_
  · rintro ⟨q, u₀⟩ hz
    obtain ⟨g₀, rfl⟩ := (leftQuotient_isOpenQuotientMap H).surjective q
    exact h.exists_conjOrbitMap_pushforward μG μH ν hHc hν b hp hpW hWp hH g₀ u₀ hz
  · rintro y ⟨z, hz, rfl⟩
    exact hfiber z hz

end Measures

end IsExpLieAlgebra

end WeylFormula

end Langlands.LinearLieGroup
