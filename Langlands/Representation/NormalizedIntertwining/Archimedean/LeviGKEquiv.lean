import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransferPrincipalSeries

/-!
# `(𝔤, K)`-isomorphisms from block isomorphisms

Let `F = ℝ` or `ℂ` and `B` a block shape of `N`. Given a space `V` of functions on
`GL_N(F)` contained in a principal series `PS(χ)`, block spaces `U_i ⊆ PS(χb_i)` containing
the block restrictions of the `K`-finite functions of `V`, and `(𝔤, K)`-isomorphisms
`E_i : U_i ≃ (δ_i)_K`, the transfers of the two directions are inverse `(𝔤, K)`-isomorphisms
between the `K`-finite functions of `V` and `I(δ, s)_K`, provided the transfers of the inverse
direction land in `V`. The file also transports the property "every `(𝔤, K)`-map kills every
proper `(𝔤, K)`-submodule" along `(𝔤, K)`-isomorphisms. See the paired Markdown.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff NNReal Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LeviTensor

/-! ### Linear extensions -/

/-- A linear extension to all functions of a linear map on a subspace of functions. -/
def extendLinear {X : Type} (U : Submodule ℂ (X → ℂ)) (f : U →ₗ[ℂ] (X → ℂ)) :
    (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  Classical.choose (LinearMap.exists_extend f)

theorem extendLinear_apply {X : Type} (U : Submodule ℂ (X → ℂ)) (f : U →ₗ[ℂ] (X → ℂ))
    (v : U) : extendLinear U f v = f v :=
  LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend f)) v

theorem extendLinear_apply_of_mem {X : Type} (U : Submodule ℂ (X → ℂ))
    (f : U →ₗ[ℂ] (X → ℂ)) {v : X → ℂ} (hv : v ∈ U) : extendLinear U f v = f ⟨v, hv⟩ :=
  extendLinear_apply U f ⟨v, hv⟩

/-! ### Transport along `(𝔤, K)`-isomorphisms -/

section Transport

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₁] [Module ℂ A₁] [AddCommGroup A₂] [Module ℂ A₂]
  [AddCommGroup B₁] [Module ℂ B₁] [AddCommGroup B₂] [Module ℂ B₂]
  {ρA₁ : Representation ℂ K A₁} {πA₁ : L →ₗ⁅ℂ⁆ Module.End ℂ A₁}
  {ρA₂ : Representation ℂ K A₂} {πA₂ : L →ₗ⁅ℂ⁆ Module.End ℂ A₂}
  {ρB₁ : Representation ℂ K B₁} {πB₁ : L →ₗ⁅ℂ⁆ Module.End ℂ B₁}
  {ρB₂ : Representation ℂ K B₂} {πB₂ : L →ₗ⁅ℂ⁆ Module.End ℂ B₂}

/-- The inverse of a `(𝔤, K)`-isomorphism is a `(𝔤, K)`-map. -/
theorem symm_mem_coefficientIntertwiners (e : A₁ ≃ₗ[ℂ] B₁)
    (he : e.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners ρA₁ πA₁ ρB₁ πB₁) :
    e.symm.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners ρB₁ πB₁ ρA₁ πA₁ := by
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp he
  refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun k v => ?_, fun x v => ?_⟩
  · apply e.injective
    have := hK k (e.symm v)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  · apply e.injective
    have := hL x (e.symm v)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm

/-- **Transport of the kernel property.** If every `(𝔤, K)`-map `A₁ → A₂` vanishes on every
proper `(𝔤, K)`-submodule of `A₁`, and `A_j ≃ B_j` are `(𝔤, K)`-isomorphisms, then every
`(𝔤, K)`-map `B₁ → B₂` vanishes on every proper `(𝔤, K)`-submodule of `B₁`. -/
theorem le_ker_of_linearEquiv (e₁ : A₁ ≃ₗ[ℂ] B₁) (e₂ : A₂ ≃ₗ[ℂ] B₂)
    (he₁ : e₁.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners ρA₁ πA₁ ρB₁ πB₁)
    (he₂ : e₂.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners ρA₂ πA₂ ρB₂ πB₂)
    (hA : ∀ T : A₁ →ₗ[ℂ] A₂, T ∈ HarishChandraPair.coefficientIntertwiners ρA₁ πA₁ ρA₂ πA₂ →
      ∀ W : Submodule ℂ A₁, IsGKSubmodule ρA₁ πA₁ W → W ≠ ⊤ → W ≤ LinearMap.ker T)
    (T : B₁ →ₗ[ℂ] B₂) (hT : T ∈ HarishChandraPair.coefficientIntertwiners ρB₁ πB₁ ρB₂ πB₂)
    (W : Submodule ℂ B₁) (hW : IsGKSubmodule ρB₁ πB₁ W) (hWne : W ≠ ⊤) :
    W ≤ LinearMap.ker T := by
  obtain ⟨h₁K, h₁L⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp he₁
  obtain ⟨hTK, hTL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hT
  obtain ⟨h₂K, h₂L⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp
    (symm_mem_coefficientIntertwiners e₂ he₂)
  have hT' : e₂.symm.toLinearMap ∘ₗ T ∘ₗ e₁.toLinearMap ∈
      HarishChandraPair.coefficientIntertwiners ρA₁ πA₁ ρA₂ πA₂ := by
    refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun k v => ?_, fun x v => ?_⟩
    · simp only [LinearMap.comp_apply, h₁K, hTK, h₂K]
    · simp only [LinearMap.comp_apply, h₁L, hTL, h₂L]
  have hW' : IsGKSubmodule ρA₁ πA₁ (W.comap e₁.toLinearMap) := by
    refine ⟨fun k w hw => ?_, fun x w hw => ?_⟩
    · rw [Submodule.mem_comap, h₁K]
      exact hW.1 k _ hw
    · rw [Submodule.mem_comap, h₁L]
      exact hW.2 x _ hw
  have hW'ne : W.comap e₁.toLinearMap ≠ ⊤ := by
    intro htop
    apply hWne
    rw [eq_top_iff]
    intro b _
    have hb : e₁.symm b ∈ W.comap e₁.toLinearMap := by
      rw [htop]
      exact Submodule.mem_top
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hb
    exact hb
  intro w hw
  have hw' : e₁.symm w ∈ W.comap e₁.toLinearMap := by
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hw
  have := hA _ hT' _ hW' hW'ne hw'
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearEquiv.map_eq_zero_iff] at this
  exact LinearMap.mem_ker.mpr this

end Transport

/-! ### `(𝔤, K)`-maps of `K`-finite functions -/

section GK

variable {F : Type} [RCLike F] {N : ℕ} {V₁ V₂ : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)}

/-- A linear map of functions carrying the `K`-finite functions of `V₁` into those of `V₂` and
commuting there with right translation by `K` and with right derivatives is a
`(𝔤, K)`-map. -/
theorem restrict_mem_coefficientIntertwiners
    (hV₁ : ∀ f ∈ V₁, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hVK₁ : ∀ k ∈ unitaryCompact F N, ∀ f ∈ V₁,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ V₁)
    (hVX₁ : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ f ∈ V₁, rightDerivative (matrixModel F N) X f ∈ V₁)
    (hV₂ : ∀ f ∈ V₂, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hVK₂ : ∀ k ∈ unitaryCompact F N, ∀ f ∈ V₂,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ V₂)
    (hVX₂ : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ f ∈ V₂, rightDerivative (matrixModel F N) X f ∈ V₂)
    (Φ : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ))
    (hΦ : ∀ f ∈ kFiniteFunctions V₁ (unitaryCompact F N),
      Φ f ∈ kFiniteFunctions V₂ (unitaryCompact F N))
    (htr : ∀ f ∈ kFiniteFunctions V₁ (unitaryCompact F N), ∀ k ∈ unitaryCompact F N,
      Φ (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k (Φ f))
    (hder : ∀ f ∈ kFiniteFunctions V₁ (unitaryCompact F N), ∀ X : Matrix (Fin N) (Fin N) F,
      Φ (rightDerivative (matrixModel F N) X f) = rightDerivative (matrixModel F N) X (Φ f)) :
    Φ.restrict hΦ ∈ HarishChandraPair.coefficientIntertwiners (kFiniteRep V₁ hVK₁)
      (kFiniteLie V₁ hV₁ hVK₁ hVX₁) (kFiniteRep V₂ hVK₂) (kFiniteLie V₂ hV₂ hVK₂ hVX₂) := by
  refine HarishChandraPair.mem_coefficientIntertwiners.mpr
    ⟨fun k v => Subtype.ext ?_, fun x v => ?_⟩
  · simp only [LinearMap.restrict_apply, kFiniteRep_apply_coe]
    exact htr v v.2 _ k.2
  · induction x using TensorProduct.inductionOn with
    | tmul z X =>
      refine Subtype.ext ?_
      simp only [kFiniteLie_tmul, LinearMap.smul_apply, map_smul, SetLike.val_smul,
        LinearMap.restrict_apply, kFiniteDerivative_apply_coe]
      rw [hder v v.2 X]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Two linear maps of functions that are mutually inverse on the `K`-finite functions of `V₁`
and `V₂` give a linear isomorphism of these spaces. -/
def restrictEquiv
    (Φ Φ' : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ))
    (hΦ : ∀ f ∈ kFiniteFunctions V₁ (unitaryCompact F N),
      Φ f ∈ kFiniteFunctions V₂ (unitaryCompact F N))
    (hΦ' : ∀ f ∈ kFiniteFunctions V₂ (unitaryCompact F N),
      Φ' f ∈ kFiniteFunctions V₁ (unitaryCompact F N))
    (h₁ : ∀ f ∈ kFiniteFunctions V₁ (unitaryCompact F N), Φ' (Φ f) = f)
    (h₂ : ∀ f ∈ kFiniteFunctions V₂ (unitaryCompact F N), Φ (Φ' f) = f) :
    kFiniteFunctions V₁ (unitaryCompact F N) ≃ₗ[ℂ] kFiniteFunctions V₂ (unitaryCompact F N) :=
  { Φ.restrict hΦ with
    invFun := Φ'.restrict hΦ'
    left_inv := fun f => Subtype.ext (h₁ f f.2)
    right_inv := fun f => Subtype.ext (h₂ f f.2) }

theorem restrictEquiv_toLinearMap
    (Φ Φ' : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ))
    (hΦ : ∀ f ∈ kFiniteFunctions V₁ (unitaryCompact F N),
      Φ f ∈ kFiniteFunctions V₂ (unitaryCompact F N))
    (hΦ' : ∀ f ∈ kFiniteFunctions V₂ (unitaryCompact F N),
      Φ' f ∈ kFiniteFunctions V₁ (unitaryCompact F N))
    (h₁ : ∀ f ∈ kFiniteFunctions V₁ (unitaryCompact F N), Φ' (Φ f) = f)
    (h₂ : ∀ f ∈ kFiniteFunctions V₂ (unitaryCompact F N), Φ (Φ' f) = f) :
    (restrictEquiv Φ Φ' hΦ hΦ' h₁ h₂).toLinearMap = Φ.restrict hΦ :=
  rfl

end GK

/-! ### The block equivalence -/

section Blocks

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The blockwise isomorphisms `E_i : U_i ≃ (δ_i)_K`, extended linearly to all functions. -/
def blockForward (δ : Blocks F B)
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (E : ∀ i, U i ≃ₗ[ℂ] (δ i).KFinite) (i : Fin B.length) :
    (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) :=
  extendLinear (U i) ((δ i).KFinite.subtype ∘ₗ (E i).toLinearMap)

/-- The inverses `E_i⁻¹ : (δ_i)_K ≃ U_i`, extended linearly to all functions. -/
def blockBackward (δ : Blocks F B)
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (E : ∀ i, U i ≃ₗ[ℂ] (δ i).KFinite) (i : Fin B.length) :
    (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) :=
  extendLinear ((δ i).KFinite) ((U i).subtype ∘ₗ (E i).symm.toLinearMap)

theorem blockForward_apply {δ : Blocks F B}
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {E : ∀ i, U i ≃ₗ[ℂ] (δ i).KFinite} {i : Fin B.length}
    {v : Langlands.GeneralLinear (B.size i) F → ℂ} (hv : v ∈ U i) :
    blockForward δ E i v = (E i ⟨v, hv⟩ : Langlands.GeneralLinear (B.size i) F → ℂ) := by
  rw [blockForward, extendLinear_apply_of_mem _ _ hv]
  rfl

theorem blockBackward_apply {δ : Blocks F B}
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {E : ∀ i, U i ≃ₗ[ℂ] (δ i).KFinite} {i : Fin B.length}
    {v : Langlands.GeneralLinear (B.size i) F → ℂ} (hv : v ∈ (δ i).KFinite) :
    blockBackward δ E i v = ((E i).symm ⟨v, hv⟩ : Langlands.GeneralLinear (B.size i) F → ℂ) := by
  rw [blockBackward, extendLinear_apply_of_mem _ _ hv]
  rfl

/-- **`(𝔤, K)`-isomorphism with block induction.** Let `V` be a space of functions on `GL_N(F)`
inside `PS(χ)`, stable under `K` and right derivatives, and `U_i ⊆ PS(χb_i)` block spaces,
stable under `K_i` and right derivatives, containing the block restrictions of the `K`-finite
functions of `V`, with `(𝔤, K)`-isomorphisms `E_i : U_i ≃ (δ_i)_K`. If every transfer with
block spaces `U_i` lands in `V`, the `K`-finite functions of `V` and `I(δ, s)_K` are
isomorphic `(𝔤, K)`-modules. -/
theorem exists_inducedEquiv (κ : CompactFactor F N) (δ : Blocks F B) (s : Fin B.length → ℂ)
    {χ : ℕ → Fˣ → ℂ} {χb : ∀ _ : Fin B.length, ℕ → Fˣ → ℂ}
    (hχ : ∀ (i : Fin B.length) (a : Fin (B.size i)) (x : Fˣ),
      χ (B.indexEquiv ⟨i, a⟩) x = χb i a x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s i)
    (hχb : ∀ (j : Fin B.length) (a : Fin (B.size j)), χb j a 1 = 1)
    (V : Submodule ℂ (Langlands.GeneralLinear N F → ℂ))
    (hV : ∀ f ∈ V, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hVK : ∀ k ∈ unitaryCompact F N, ∀ f ∈ V,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈ V)
    (hVX : ∀ (X : Matrix (Fin N) (Fin N) F), ∀ f ∈ V, rightDerivative (matrixModel F N) X f ∈ V)
    (hVPS : ∀ h ∈ V, h ∈ principalSeries F N χ)
    (U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ))
    (hUPS : ∀ i, U i ≤ principalSeries F (B.size i) (χb i))
    (hUtr : ∀ i, ∀ v ∈ U i, ∀ k ∈ unitaryCompact F (B.size i), (fun t => v (t * k)) ∈ U i)
    (hUder : ∀ i, ∀ v ∈ U i, ∀ Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F,
      rightDerivative (matrixModel F (B.size i)) Y v ∈ U i)
    (hU : ∀ i, ∀ h ∈ kFiniteFunctions V (unitaryCompact F N), blockRestriction s i h ∈ U i)
    (E : ∀ i, U i ≃ₗ[ℂ] (δ i).KFinite)
    (hEtr : ∀ i (v : U i) (k : Langlands.GeneralLinear (B.size i) F)
      (hk : k ∈ unitaryCompact F (B.size i)),
      ((E i ⟨_, hUtr i v v.2 k hk⟩ : (δ i).KFinite) : Langlands.GeneralLinear (B.size i) F → ℂ) =
        fun t => (E i v : Langlands.GeneralLinear (B.size i) F → ℂ) (t * k))
    (hEder : ∀ i (v : U i) (Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F),
      ((E i ⟨_, hUder i v v.2 Y⟩ : (δ i).KFinite) : Langlands.GeneralLinear (B.size i) F → ℂ) =
        rightDerivative (matrixModel F (B.size i)) Y
          (E i v : Langlands.GeneralLinear (B.size i) F → ℂ))
    (hback : ∀ (D : TransferData F B s U) (h : Langlands.GeneralLinear N F → ℂ), h ∈ D.S →
      D.transfer κ h ∈ V) :
    ∃ e : kFiniteFunctions V (unitaryCompact F N) ≃ₗ[ℂ] inducedKFinite δ s,
      e.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners (kFiniteRep V hVK)
        (kFiniteLie V hV hVK hVX) (inducedRep δ s) (inducedLie δ s) := by
  have hδtr : ∀ i, ∀ v ∈ (δ i).KFinite, ∀ k ∈ unitaryCompact F (B.size i),
      (fun t => v (t * k)) ∈ (δ i).KFinite := fun i v hv k hk =>
    rightTranslation_mem_kFiniteFunctions (δ i).space _ (fun k _ f hf => (δ i).translate k f hf)
      hv hk
  have hδder : ∀ i, ∀ v ∈ (δ i).KFinite, ∀ Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F,
      rightDerivative (matrixModel F (B.size i)) Y v ∈ (δ i).KFinite := fun i v hv Y =>
    ⟨(δ i).derivative Y v hv.1, rightDerivative_mem_kFiniteVectors (δ i).space _ (δ i).smooth
      (fun k _ f hf => (δ i).translate k f hf) hv Y⟩
  have hEtr' : ∀ i (w : (δ i).KFinite) (k : Langlands.GeneralLinear (B.size i) F)
      (hk : k ∈ unitaryCompact F (B.size i)),
      (((E i).symm ⟨_, hδtr i w w.2 k hk⟩ : U i) : Langlands.GeneralLinear (B.size i) F → ℂ) =
        fun t => ((E i).symm w : Langlands.GeneralLinear (B.size i) F → ℂ) (t * k) := by
    intro i w k hk
    have h := hEtr i ((E i).symm w) k hk
    rw [LinearEquiv.apply_symm_apply] at h
    have e : (⟨_, hδtr i w w.2 k hk⟩ : (δ i).KFinite) =
        E i ⟨_, hUtr i _ ((E i).symm w).2 k hk⟩ := Subtype.ext h.symm
    rw [e, LinearEquiv.symm_apply_apply]
  have hEder' : ∀ i (w : (δ i).KFinite) (Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F),
      (((E i).symm ⟨_, hδder i w w.2 Y⟩ : U i) : Langlands.GeneralLinear (B.size i) F → ℂ) =
        rightDerivative (matrixModel F (B.size i)) Y
          ((E i).symm w : Langlands.GeneralLinear (B.size i) F → ℂ) := by
    intro i w Y
    have h := hEder i ((E i).symm w) Y
    rw [LinearEquiv.apply_symm_apply] at h
    have e : (⟨_, hδder i w w.2 Y⟩ : (δ i).KFinite) =
        E i ⟨_, hUder i _ ((E i).symm w).2 Y⟩ := Subtype.ext h.symm
    rw [e, LinearEquiv.symm_apply_apply]
  have hsmU : ∀ i, ∀ v ∈ U i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v :=
    fun i v hv => (hUPS i hv).1
  have hsmδ : ∀ i, ∀ v ∈ (δ i).KFinite, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ v :=
    fun i v hv => (δ i).smooth v hv.1
  let D₁ : TransferData F B s fun i => (δ i).KFinite :=
    restrictionTransferData s hχ hχb (kFiniteFunctions V (unitaryCompact F N))
      (fun h hh => hVPS h hh.1) (fun h hh => hh.2)
      (fun h hh k hk => rightTranslation_mem_kFiniteFunctions V _ hVK hh hk)
      (fun h hh X => ⟨hVX X h hh.1, rightDerivative_mem_kFiniteVectors V _ hV hVK hh X⟩)
      U hU hsmU hsmδ (blockForward δ E)
      (fun i v hv => by rw [blockForward_apply hv]; exact (E i ⟨v, hv⟩).2)
      (fun i v hv k hk => by
        rw [blockForward_apply (hUtr i v hv k hk), blockForward_apply hv]
        exact hEtr i ⟨v, hv⟩ k hk)
      (fun i v hv Y => by
        rw [blockForward_apply (hUder i v hv Y), blockForward_apply hv]
        exact hEder i ⟨v, hv⟩ Y)
  let D₂ : TransferData F B s U :=
    inducedTransferData s δ hsmU (blockBackward δ E)
      (fun i v hv => by rw [blockBackward_apply hv]; exact ((E i).symm ⟨v, hv⟩).2)
      (fun i v hv k hk => by
        rw [blockBackward_apply (hδtr i v hv k hk), blockBackward_apply hv]
        exact hEtr' i ⟨v, hv⟩ k hk)
      (fun i v hv Y => by
        rw [blockBackward_apply (hδder i v hv Y), blockBackward_apply hv]
        exact hEder' i ⟨v, hv⟩ Y)
  have hΦ : ∀ f ∈ kFiniteFunctions V (unitaryCompact F N),
      D₁.transfer κ f ∈ kFiniteFunctions (inducedSpace δ s) (unitaryCompact F N) :=
    fun f hf => D₁.transfer_mem_inducedKFinite κ hf
  have hΦ' : ∀ f ∈ kFiniteFunctions (inducedSpace δ s) (unitaryCompact F N),
      D₂.transfer κ f ∈ kFiniteFunctions V (unitaryCompact F N) :=
    fun f hf => D₂.transfer_mem_kFiniteFunctions κ hf (hback D₂ f hf)
  have h₁ : ∀ f ∈ kFiniteFunctions V (unitaryCompact F N),
      D₂.transfer κ (D₁.transfer κ f) = f := fun f hf =>
    D₁.transfer_transfer κ D₂ (fun i v (hv : v ∈ U i) => by
      change blockBackward δ E i (blockForward δ E i v) = v
      rw [blockForward_apply hv, blockBackward_apply (E i ⟨v, hv⟩).2]
      simp) hf
  have h₂ : ∀ f ∈ kFiniteFunctions (inducedSpace δ s) (unitaryCompact F N),
      D₁.transfer κ (D₂.transfer κ f) = f := fun f hf =>
    D₂.transfer_transfer κ D₁ (fun i v (hv : v ∈ (δ i).KFinite) => by
      change blockForward δ E i (blockBackward δ E i v) = v
      rw [blockBackward_apply hv, blockForward_apply ((E i).symm ⟨v, hv⟩).2]
      simp) hf
  refine ⟨restrictEquiv _ _ hΦ hΦ' h₁ h₂, ?_⟩
  rw [restrictEquiv_toLinearMap]
  exact restrict_mem_coefficientIntertwiners hV hVK hVX
    (fun f (hf : f ∈ inducedSpace δ s) => hf.1)
    (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X) _ hΦ
    (fun f hf k hk => D₁.transfer_rightTranslation κ hf hk)
    (fun f hf X => (D₁.transfer_rightDerivative κ hf X).symm)

end Blocks

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
