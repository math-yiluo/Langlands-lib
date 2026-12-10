import Langlands.Representation.RealReductive.EllipticRhoCoverExpansion
import Langlands.Representation.RealReductive.ZeroReductiveCompactCartan
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionStatement

/-!
# From the compact-Cartan formula on `⁰G` to the signed numerator on the ρ-cover of `G`

Let `G` have connected real points, `⁰G` be connected, `𝔥` an elliptic Cartan subalgebra of `𝔤`
with positive systems `P` and `P₀`, and `𝔱` a compact Cartan subalgebra of `⁰𝔤` contained in
`𝔥`. Suppose that `Θ` satisfies on `⁰G` the character formula `IsCompactCartanCharacterFormula`
on the compact Cartan subgroup of `𝔱`, with parameter `λ₀` and positive system `Δ`, and that `Δ`
consists of the restrictions to `𝔱` of the elements of `P₀`. Assume moreover that

* every element of the Cartan subgroup `B` of `𝔥` is an exponential
  (`EllipticCartanSubgroupExpStatement`),
* `ε_I(w) = det(Ad(n)|_𝔥)` (`EllipticCartanWeylSignStatement`), and
* the root spaces are one-dimensional (`CartanRootSpaceFinrankStatement`).

Then `Θ` has the signed alternating expansion on the ρ-cover of `B` for `P`, with the sign
`ε_I(P₀, P)` (`HasSignedCartanNumerator 𝔥 P₀ P`), for a form `λ` on `𝔥` that restricts to `λ₀`
(`zeroGroupNumeratorTranscription`). Here `P₀` is the positive system whose restrictions to `𝔱`
form `Δ`, and `P` is arbitrary.

The proof writes the formula on `𝔥`: the Cartan subgroup `B` of `𝔥` is the compact Cartan
subgroup of `𝔱`, the Weyl groups agree (`cartanWeylGroupEquiv`), `det(Ad(n)|_𝔥) = det(Ad(n)|_𝔱)`,
the sign exponents agree, the character of `B` on the root space of `−α|_𝔱` is `ξ_α⁻¹`, and
`ρ_Δ = ρ_{P₀}|_𝔱`. It then applies `hasSignedCartanNumerator_of_weylFormula`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (hR : R.IsInnerType) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {𝔱 : LieSubalgebra ℝ (R.zeroReductive hR).lieAlgebra}
  (h𝔱𝔥 : ∀ X : 𝔱, ∃ Y : 𝔥,
    ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸))

open Classical

/-! ### Restricting roots to `𝔱` -/

include h𝔱𝔥 in
/-- A set `Δ` of forms on `𝔱` described as the restrictions of the elements of `P₀` is the image
of `P₀` under `α ↦ α ∘ ι`. -/
theorem eq_coe_image_comp_zeroCartanInclusion {P₀ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : ∀ α' : 𝔱 →ₗ[ℝ] ℂ, α' ∈ Δ ↔ ∃ α ∈ P₀, ∀ (X : 𝔱) (Y : 𝔥),
      ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → α' X = α Y) :
    Δ = ↑(P₀.image fun α => α ∘ₗ R.zeroCartanLinearInclusion hR h𝔱𝔥) := by
  ext α'
  rw [hΔ]
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨α, hα, h⟩
    exact ⟨α, hα, LinearMap.ext fun X => (h X _ rfl).symm⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α, hα, fun X Y hXY => ?_⟩
    rw [LinearMap.comp_apply, (zeroCartanInclusion_eq_iff hR h𝔱𝔥).2 hXY]

include h𝔱𝔥 in
/-- Restriction to `𝔱` is injective on a positive system of roots of `𝔥`. -/
theorem injOn_comp_zeroCartanInclusion (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱)
    (hh : R.IsCartanSubalgebra 𝔥) {P₀ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP₀ : R.IsCartanPositiveSystem 𝔥 P₀) :
    Set.InjOn (fun α : 𝔥 →ₗ[ℝ] ℂ => α ∘ₗ R.zeroCartanLinearInclusion hR h𝔱𝔥) ↑P₀ := by
  intro α hα β hβ h
  exact cartanRoot_ext_of_zeroCartanInclusion hR h𝔱𝔥 h𝔱 hh (hP₀.isCartanRoot hα)
    (hP₀.isCartanRoot hβ) fun X => LinearMap.congr_fun h X

include h𝔱𝔥 in
/-- `ρ_Δ = ρ_{P₀} ∘ ι` when `Δ` is the set of restrictions of `P₀` to `𝔱`. -/
theorem rho_apply_eq_rhoFunctional (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱)
    (hh : R.IsCartanSubalgebra 𝔥) {P₀ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP₀ : R.IsCartanPositiveSystem 𝔥 P₀) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : Δ = ↑(P₀.image fun α => α ∘ₗ R.zeroCartanLinearInclusion hR h𝔱𝔥)) (X : 𝔱) :
    rho Δ X = R.rhoFunctional 𝔥 P₀ (R.zeroCartanLinearInclusion hR h𝔱𝔥 X) := by
  rw [hΔ, rho, finsum_mem_coe_finset,
    Finset.sum_image (injOn_comp_zeroCartanInclusion hR h𝔱𝔥 h𝔱 hh hP₀), rhoFunctional,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    Complex.real_smul, smul_eq_mul]
  simp only [LinearMap.comp_apply]
  push_cast
  ring

/-! ### The normalizer of `B` acting on `𝔱` -/

include h𝔱𝔥 in
/-- An element `n` of the normalizer of `B` in `⁰G` maps `𝔱` into itself. -/
theorem adjoint_zeroReductive_mem_of_mem_normalizer (hθ : R.IsThetaStableCartan 𝔥)
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) {n : R.zeroGroup}
    (hn : n ∈ Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    {X : (R.zeroReductive hR).lieAlgebra} (hX : X ∈ 𝔱) :
    (R.zeroReductive hR).adjoint n X ∈ 𝔱 := by
  have hg := conjSubalgebra_eq_of_mem_normalizer hR hθ hn
  set ι := R.zeroCartanLinearInclusion hR h𝔱𝔥 with hι
  have h1 : R.adjoint (n : G) ((ι ⟨X, hX⟩ : 𝔥) : R.lieAlgebra) ∈ 𝔥 :=
    adjoint_mem_of_conjSubalgebra_eq hg (ι ⟨X, hX⟩).2
  have h2 : R.adjoint (n : G) ((ι ⟨X, hX⟩ : 𝔥) : R.lieAlgebra) ∈ R.lieZeroGroup :=
    R.adjoint_mem_lieZeroGroup _ (zeroCartanInclusion_mem_lieZeroGroup hR h𝔱𝔥 _)
  obtain ⟨X', hX'⟩ := exists_zeroCartanInclusion_eq hR h𝔱𝔥 h𝔱 hθ.1 (Y := ⟨_, h1⟩) h2
  have h3 : (R.zeroReductive hR).adjoint n X = X' := by
    apply Subtype.ext
    rw [coe_adjoint_zeroReductive]
    exact congrArg (fun Y : 𝔥 => ((Y : R.lieAlgebra) : 𝔸)) hX'.symm
  rw [h3]
  exact X'.2

/-! ### The transcription -/

include h𝔱𝔥 in
/-- **The compact-Cartan formula on `⁰G` gives the signed numerator on the ρ-cover of `G`**,
given `EllipticCartanSubgroupExpStatement`, `EllipticCartanWeylSignStatement` and
`CartanRootSpaceFinrankStatement`. -/
theorem hasSignedCartanNumerator_of_compactCartanCharacterFormula
    (hI1 : EllipticCartanSubgroupExpStatement R) (hI2 : EllipticCartanWeylSignStatement R)
    (hI3 : CartanRootSpaceFinrankStatement R) (hconn : R.IsConnectedRealPoints)
    [hc : ConnectedSpace R.zeroGroup] (h𝔥 : R.IsEllipticCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (Θ : R.zeroGroup → ℂ) (lam₀ : 𝔱 →ₗ[ℝ] ℂ)
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (h𝔱 : (R.zeroReductive hR).IsCompactCartan 𝔱)
    (hform : (R.zeroReductive hR).IsCompactCartanCharacterFormula 𝔱 lam₀ Δ
      (fun g => Θ (g : R.zeroGroup)))
    {P₀ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP₀ : R.IsCartanPositiveSystem 𝔥 P₀)
    (hΔ : ∀ α' : 𝔱 →ₗ[ℝ] ℂ, α' ∈ Δ ↔ ∃ α ∈ P₀, ∀ (X : 𝔱) (Y : 𝔥),
      ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → α' X = α Y) :
    ∃ lam : 𝔥 →ₗ[ℝ] ℂ,
      (∀ (X : 𝔱) (Y : 𝔥), ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) =
        ((Y : R.lieAlgebra) : 𝔸) → lam₀ X = lam Y) ∧
      R.HasSignedCartanNumerator 𝔥 P₀ P Θ lam := by
  obtain ⟨ξ, d, ζ, hξc, hξd, hζ, hΘ⟩ := hform
  have hh : R.IsCartanSubalgebra 𝔥 := h𝔥.1.1
  have h𝔱c : (R.zeroReductive hR).IsCartanSubalgebra 𝔱 := h𝔱.1
  have hdim : ∀ α, R.IsCartanRoot 𝔥 α → Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1 :=
    hI3 𝔥 h𝔥.1
  set ι := R.zeroCartanLinearInclusion hR h𝔱𝔥 with hι
  have hB := cartanSubgroup_eq_compactCartanSubgroup hR h𝔱𝔥 h𝔱c hh
  set eB : R.cartanSubgroup 𝔥 ≃* (R.zeroReductive hR).compactCartanSubgroup 𝔱 :=
    MulEquiv.subgroupCongr hB with heB
  set φ := cartanWeylGroupEquiv hR h𝔱𝔥 hconn h𝔱c hh with hφ
  have heBc : Continuous eB := continuous_induced_rng.2 continuous_subtype_val
  set ψ : R.cartanSubgroup 𝔥 →* ℂˣ :=
    (ξ (QuotientGroup.mk (1 : weylNormalizer (Subgroup.connectedComponentOfOne R.zeroGroup)
      ((R.zeroReductive hR).compactCartanSubgroup 𝔱)))).comp eB.toMonoidHom with hψdef
  have hψc : Continuous ψ := (hξc _).comp heBc
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ι
    (LinearMap.ker_eq_bot.2 (zeroCartanInclusion_injective hR h𝔱𝔥))
  set lam : 𝔥 →ₗ[ℝ] ℂ := lam₀ ∘ₗ g with hlam
  have hlamι : ∀ X : 𝔱, lam (ι X) = lam₀ X := fun X => by
    rw [hlam, LinearMap.comp_apply, ← LinearMap.comp_apply g ι, hg, LinearMap.id_apply]
  have hΔ' := eq_coe_image_comp_zeroCartanInclusion hR h𝔱𝔥 hΔ
  have hρ : ∀ X : 𝔱, rho Δ X = R.rhoFunctional 𝔥 P₀ (ι X) :=
    rho_apply_eq_rhoFunctional hR h𝔱𝔥 h𝔱c hh hP₀ hΔ'
  -- exponentials of `𝔥 ∩ ⁰𝔤` are exponentials of `𝔱`
  have hexpB : ∀ (Y : R.cartanZeroLieAlgebra 𝔥) (X : 𝔱), ι X = R.cartanZeroToCartan 𝔥 Y →
      ∀ b : R.cartanSubgroup 𝔥, (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y →
        ((eB b : (R.zeroReductive hR).compactCartanSubgroup 𝔱) : R.zeroGroup) =
          (R.zeroReductive hR).exp (X : (R.zeroReductive hR).lieAlgebra) := by
    intro Y X hX b hb
    apply Subtype.ext
    rw [R.coe_exp_zeroReductive hR]
    show ((b : R.zeroGroup) : G) = _
    rw [hb, coe_cartanZeroExp, ← hX]
    rfl
  -- the identity of the Weyl group
  have hξ1 := (hξd 1 (fun X hX => by rw [OneMemClass.coe_one, map_one]; exact hX)
    (fun X hX => by rw [OneMemClass.coe_one, inv_one, map_one]; exact hX)).1
  have hψ : ∀ (Y : R.cartanZeroLieAlgebra 𝔥) (b : R.cartanSubgroup 𝔥),
      (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y →
      ((ψ b : ℂˣ) : ℂ) =
        Complex.exp ((lam - R.rhoFunctional 𝔥 P₀) (R.cartanZeroToCartan 𝔥 Y)) := by
    intro Y b hb
    obtain ⟨X, hX⟩ := exists_zeroCartanInclusion_eq hR h𝔱𝔥 h𝔱c hh
      (cartanZeroToCartan_mem_lieZeroGroup Y)
    have h1 := hξ1 X (eB b) (hexpB Y X hX b hb)
    show ((ξ _ (eB b) : ℂˣ) : ℂ) = _
    rw [h1, ← hX, LinearMap.sub_apply, LinearMap.sub_apply, hlamι, ← hρ]
    congr 2
    show lam₀ _ = lam₀ X
    congr 1
    apply Subtype.ext
    show (R.zeroReductive hR).adjoint ((1 : R.zeroGroup))⁻¹ (X : (R.zeroReductive hR).lieAlgebra)
      = X
    rw [inv_one, map_one]
    rfl
  refine ⟨lam, fun X Y hXY => ?_, hasSignedCartanNumerator_of_weylFormula hconn hR h𝔥 hdim hP₀
    hP Θ lam ψ hψc hψ (fun w b => ((ξ (φ w) (eB b) : ℂˣ) : ℂ)) (fun w => d (φ w)) ?_ ?_ ?_⟩
  · rw [← (zeroCartanInclusion_eq_iff hR h𝔱𝔥).2 hXY, hlamι]
  · -- the Weyl translates
    intro n h
    have hg := conjSubalgebra_eq_of_mem_normalizer hR h𝔥.1 n.2
    set n' : weylNormalizer (Subgroup.connectedComponentOfOne R.zeroGroup)
        ((R.zeroReductive hR).compactCartanSubgroup 𝔱) :=
      ⟨n, (normalizer_cartanSubgroup_eq hR h𝔱𝔥 h𝔱c hh) ▸ n.2⟩ with hn'
    have hnt : ∀ X ∈ 𝔱.toSubmodule,
        (R.zeroReductive hR).adjoint (n' : R.zeroGroup) X ∈ 𝔱.toSubmodule :=
      fun X hX => adjoint_zeroReductive_mem_of_mem_normalizer hR h𝔱𝔥 h𝔥.1 h𝔱c n.2 hX
    have hnt' : ∀ X ∈ 𝔱, (R.zeroReductive hR).adjoint (n' : R.zeroGroup)⁻¹ X ∈ 𝔱 :=
      fun X hX => adjoint_zeroReductive_mem_of_mem_normalizer hR h𝔱𝔥 h𝔥.1 h𝔱c
        (Subgroup.inv_mem _ n.2) hX
    have hξn := (hξd n' hnt hnt').1
    obtain ⟨Y, hY⟩ := hI1 hc 𝔥 h𝔥 (h : R.zeroGroup) h.2
    obtain ⟨X, hX⟩ := exists_zeroCartanInclusion_eq hR h𝔱𝔥 h𝔱c hh
      (cartanZeroToCartan_mem_lieZeroGroup Y)
    have hL := hξn X (eB h) (hexpB Y X hX h hY.symm)
    -- `n⁻¹ h n = exp(Ad(n)⁻¹ Y)`
    have hWmem : ((cartanAdjointInv hg (R.cartanZeroToCartan 𝔥 Y) : 𝔥) : R.lieAlgebra) ∈
        R.lieZeroGroup :=
      R.adjoint_mem_lieZeroGroup _ (cartanZeroToCartan_mem_lieZeroGroup Y)
    obtain ⟨Y', hY'⟩ := exists_cartanZeroToCartan_eq hWmem
    have hconjexp : ((R.cartanConj 𝔥 n h : R.cartanSubgroup 𝔥) : R.zeroGroup) =
        R.cartanZeroExp 𝔥 Y' := by
      apply Subtype.ext
      rw [coe_cartanConj, coe_cartanZeroExp, hY', coe_cartanAdjointInv, R.exp_adjoint_eq,
        inv_inv, ← coe_cartanZeroExp, hY]
      rfl
    have hψn := hψ Y' (R.cartanConj 𝔥 n h) hconjexp
    rw [hY'] at hψn
    -- the ρ-shift on `exp Y`
    have hP' := isCartanPositiveSystem_image_normalizerTransport hR h𝔥.1 hP₀ n
    have hshift : ((R.rhoShiftCharacter 𝔥 P₀ (P₀.image (R.normalizerTransport hR h𝔥.1 n)) h :
        ℂˣ) : ℂ) = Complex.exp (∑ α ∈ P₀.image (R.normalizerTransport hR h𝔥.1 n) \ P₀,
          α (R.cartanZeroToCartan 𝔥 Y)) := by
      rw [rhoShiftCharacter_apply, Units.coe_prod, Complex.exp_sum]
      refine Finset.prod_congr rfl fun α hα => ?_
      exact cartanRootCharacter_cartanZeroExp_of_finrank_one
        (hdim α (hP'.isCartanRoot (Finset.mem_sdiff.1 hα).1)) Y h hY.symm
    -- `ρ_{P₀}(Ad(n)⁻¹ Y) = ρ_{P₀}(Y) + Σ_{n·P₀ \ P₀} α(Y)`
    have hsum := congrArg (fun f : 𝔥 →ₗ[ℝ] ℂ => f (R.cartanZeroToCartan 𝔥 Y))
      (rhoFunctional_add_sum_sdiff hP₀ hP')
    simp only [LinearMap.add_apply, LinearMap.sum_apply] at hsum
    have hρimg : R.rhoFunctional 𝔥 (P₀.image (R.normalizerTransport hR h𝔥.1 n))
        (R.cartanZeroToCartan 𝔥 Y) =
          R.rhoFunctional 𝔥 P₀ (cartanAdjointInv hg (R.cartanZeroToCartan 𝔥 Y)) := by
      rw [rhoFunctional, rhoFunctional, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, LinearMap.sum_apply,
        Finset.sum_image (normalizerTransport_injective hR h𝔥.1 n).injOn]
      rfl
    -- `ι(Ad(n)⁻¹ X) = Ad(n)⁻¹ Y`
    have hZ : ι ⟨(R.zeroReductive hR).adjoint (n' : R.zeroGroup)⁻¹ X, hnt' X X.2⟩ =
        cartanAdjointInv hg (R.cartanZeroToCartan 𝔥 Y) := by
      apply Subtype.ext
      apply Subtype.ext
      show (((R.zeroReductive hR).adjoint (n' : R.zeroGroup)⁻¹ X :
          (R.zeroReductive hR).lieAlgebra) : 𝔸) =
        ((R.adjoint ((n : R.zeroGroup) : G)⁻¹ (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) :
          R.lieAlgebra) : 𝔸)
      rw [coe_adjoint_zeroReductive, ← hX]
      rfl
    have hw : (R.zeroReductive hR).weylAct 𝔱 (n' : R.zeroGroup) hnt' lam₀ X =
        lam (cartanAdjointInv hg (R.cartanZeroToCartan 𝔥 Y)) := by
      rw [← hZ, hlamι]
      rfl
    show ((ξ (φ (n : R.cartanWeylGroup 𝔥)) (eB h) : ℂˣ) : ℂ) = _
    rw [cartanWeylGroupEquiv_mk, hL, hshift, hψn, ← Complex.exp_add]
    congr 1
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hρ, hX, hw, ← hρimg, ← hsum]
    ring
  · -- the determinants
    intro n P' hconj
    have hg := conjSubalgebra_eq_of_mem_normalizer hR h𝔥.1 n.2
    have hn𝔥 : ∀ X ∈ 𝔥.toSubmodule, R.adjoint ((n : R.zeroGroup) : G) X ∈ 𝔥.toSubmodule :=
      fun X hX => adjoint_mem_of_conjSubalgebra_eq hg hX
    set n' : weylNormalizer (Subgroup.connectedComponentOfOne R.zeroGroup)
        ((R.zeroReductive hR).compactCartanSubgroup 𝔱) :=
      ⟨n, (normalizer_cartanSubgroup_eq hR h𝔱𝔥 h𝔱c hh) ▸ n.2⟩ with hn'
    have hnt : ∀ X ∈ 𝔱.toSubmodule,
        (R.zeroReductive hR).adjoint (n' : R.zeroGroup) X ∈ 𝔱.toSubmodule :=
      fun X hX => adjoint_zeroReductive_mem_of_mem_normalizer hR h𝔱𝔥 h𝔥.1 h𝔱c n.2 hX
    have hnt' : ∀ X ∈ 𝔱, (R.zeroReductive hR).adjoint (n' : R.zeroGroup)⁻¹ X ∈ 𝔱 :=
      fun X hX => adjoint_zeroReductive_mem_of_mem_normalizer hR h𝔱𝔥 h𝔥.1 h𝔱c
        (Subgroup.inv_mem _ n.2) hX
    show d (φ (n : R.cartanWeylGroup 𝔥)) = _
    rw [cartanWeylGroupEquiv_mk, (hξd n' hnt hnt').2, hI2 hc 𝔥 h𝔥 P hP n n.2 hn𝔥 P' hconj,
      det_adjoint_restrict_eq_zeroReductive hR h𝔱𝔥 h𝔱c hh (n : R.zeroGroup) hn𝔥 hnt]
  · -- the formula at regular elements
    intro h hreg
    have hg0 : (h : R.zeroGroup) ∈ (R.zeroReductive hR).compactCartanSubgroup 𝔱 := hB ▸ h.2
    have key := hΘ ⟨h, R.mem_zeroGroup_zeroReductive hR h⟩ hg0
      ((R.isRegular_zeroReductive_iff hR (h : R.zeroGroup)).2 hreg)
    rw [signExponent_zeroReductive hR] at key
    have hprod : ∏ᶠ α' ∈ Δ, (1 - ((ζ α' ⟨h, hg0⟩ : ℂˣ) : ℂ)) =
        ∏ α ∈ P₀, (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)) := by
      rw [hΔ', finprod_mem_coe_finset,
        Finset.prod_image (injOn_comp_zeroCartanInclusion hR h𝔱𝔥 h𝔱c hh hP₀)]
      refine Finset.prod_congr rfl fun α hα => ?_
      have hneg : R.IsCartanRoot 𝔥 (-α) := (hP₀.1 (-α)).2 (Or.inr (by rw [neg_neg]; exact hα))
      have hmem : α ∘ₗ ι ∈ Δ := by
        rw [hΔ']
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hα)
      have hζα : ((ζ (α ∘ₗ ι) ⟨h, hg0⟩ : ℂˣ) : ℂ) =
          (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ) := by
        rw [← cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan h𝔥.1) α h]
        refine eq_cartanRootCharacter_of_rootSpace hR h𝔱𝔥 h𝔱c hh hneg (hdim _ hneg) h ?_
        intro v hv
        rw [LinearMap.neg_comp] at hv
        exact hζ (α ∘ₗ ι) hmem ⟨h, hg0⟩ v hv
      show 1 - ((ζ (α ∘ₗ ι) ⟨h, hg0⟩ : ℂˣ) : ℂ) = _
      rw [hζα]
    have hsum : ∑ᶠ w : (R.zeroReductive hR).compactWeylGroup 𝔱,
        d w * ((ξ w ⟨h, hg0⟩ : ℂˣ) : ℂ) =
          ∑ᶠ w : R.cartanWeylGroup 𝔥, d (φ w) * ((ξ (φ w) (eB h) : ℂˣ) : ℂ) :=
      (finsum_comp_equiv φ.toEquiv
        (f := fun w => d w * ((ξ w ⟨h, hg0⟩ : ℂˣ) : ℂ))).symm
    show Θ h * _ = _ * ∑ᶠ w : R.cartanWeylGroup 𝔥, d (φ w) * ((ξ (φ w) (eB h) : ℂˣ) : ℂ)
    rw [← hprod, ← hsum]
    exact key

end RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The compact-Cartan formula on `⁰G` gives the signed numerator on the ρ-cover of `G`.**
Given `EllipticCartanSubgroupExpStatement R`, `EllipticCartanWeylSignStatement R` and
`CartanRootSpaceFinrankStatement R`: let `G` have connected real points, `⁰G` be connected, `𝔥`
an elliptic Cartan subalgebra of `𝔤` with positive systems `P` and `P₀`, and `𝔱 ⊆ 𝔥` a compact
Cartan subalgebra of `⁰𝔤`. If `Θ` satisfies on `⁰G` the formula `IsCompactCartanCharacterFormula`
of parameter `λ₀` and positive system `Δ`, and `Δ` is the set of restrictions to `𝔱` of the
elements of `P₀`, then `Θ` has the signed numerator `HasSignedCartanNumerator 𝔥 P₀ P Θ λ` for a
form `λ` on `𝔥` restricting to `λ₀`. -/
theorem zeroGroupNumeratorTranscription (R : RealReductiveGroup 𝔸 G)
    (hI1 : EllipticCartanSubgroupExpStatement R) (hI2 : EllipticCartanWeylSignStatement R)
    (hI3 : CartanRootSpaceFinrankStatement R) :
    ∀ hconn : R.IsConnectedRealPoints,
    let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
    let R₀ := R.zeroReductive hR
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
      (ConnectedSpace R.zeroGroup →
        ∀ (Θ : R.zeroGroup → ℂ) (𝔱 : LieSubalgebra ℝ R₀.lieAlgebra) (lam₀ : 𝔱 →ₗ[ℝ] ℂ)
          (Δ : Set (𝔱 →ₗ[ℝ] ℂ)), R₀.IsCompactCartan 𝔱 →
          R₀.IsCompactCartanCharacterFormula 𝔱 lam₀ Δ (fun g => Θ (g : R.zeroGroup)) →
          (∀ X : 𝔱, ∃ Y : 𝔥, ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸)) →
          ∀ P₀ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P₀ →
          (∀ α' : 𝔱 →ₗ[ℝ] ℂ, α' ∈ Δ ↔ ∃ α ∈ P₀, ∀ (X : 𝔱) (Y : 𝔥),
            ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → α' X = α Y) →
          ∃ lam : 𝔥 →ₗ[ℝ] ℂ,
            (∀ (X : 𝔱) (Y : 𝔥), ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) →
              lam₀ X = lam Y) ∧
            R.HasSignedCartanNumerator 𝔥 P₀ P Θ lam) := by
  intro hconn hR R₀ 𝔥 h𝔥 P hP hc Θ 𝔱 lam₀ Δ h𝔱 hform h𝔱𝔥 P₀ hP₀ hΔ
  exact hasSignedCartanNumerator_of_compactCartanCharacterFormula hR h𝔱𝔥 hI1 hI2 hI3 hconn
    (hc := hc) h𝔥 hP Θ lam₀ Δ h𝔱 hform hP₀ hΔ

end Langlands.RealReductive
