import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.CartanSubgroupStatement

/-!
# Transport of roots by elements normalizing a Cartan subalgebra

For a linear real reductive group `R`, a Lie subalgebra `𝔥` of `𝔤` and `g ∈ G` with
`Ad(g) 𝔥 = 𝔥` (`R.conjSubalgebra g 𝔥 = 𝔥`), this module transports `ℝ`-linear functionals
`β : 𝔥 → ℂ` by `g · β = β ∘ Ad(g)⁻¹` (`cartanRootTransport`) and proves:

* `Ad(g)` maps the root space of `β` onto that of `g · β` (`map_cartanRootSpace_transport`);
* `ξ_{g·β}(g h g⁻¹) = ξ_β(h)` for `h` and `g h g⁻¹` in the Cartan subgroup `H`
  (`cartanRootCharacter_transport`);
* `g · β` is a root, an imaginary root, exactly when `β` is, and `g` maps positive systems to
  positive systems (`isCartanPositiveSystem_image_transport`);
* `IsConjugatePositiveSystem 𝔥 g P P'` holds exactly when `P'` is the image of `P` under the
  transport (`isConjugatePositiveSystem_iff_eq_image`).
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {g : G}

/-! ### `Ad(g)` on `𝔥` -/

theorem adjoint_inv_adjoint (g : G) (X : R.lieAlgebra) : R.adjoint g⁻¹ (R.adjoint g X) = X := by
  rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

theorem adjoint_adjoint_inv (g : G) (X : R.lieAlgebra) : R.adjoint g (R.adjoint g⁻¹ X) = X := by
  rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem complexAdjoint_mul_apply (a b : G) (X : R.complexLieAlgebra) :
    R.complexAdjoint (a * b) X = R.complexAdjoint a (R.complexAdjoint b X) := by
  rw [map_mul]
  rfl

theorem complexAdjoint_complexAdjoint_inv (g : G) (X : R.complexLieAlgebra) :
    R.complexAdjoint g (R.complexAdjoint g⁻¹ X) = X := by
  rw [← complexAdjoint_mul_apply, mul_inv_cancel, map_one]
  rfl

theorem adjoint_mem_of_conjSubalgebra_eq (hg : R.conjSubalgebra g 𝔥 = 𝔥) {Y : R.lieAlgebra}
    (hY : Y ∈ 𝔥) : R.adjoint g Y ∈ 𝔥 := by
  rw [← hg]
  exact (LieSubalgebra.mem_map _ _ _).2 ⟨Y, hY, rfl⟩

theorem adjoint_inv_mem_of_conjSubalgebra_eq (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    {Y : R.lieAlgebra} (hY : Y ∈ 𝔥) : R.adjoint g⁻¹ Y ∈ 𝔥 := by
  rw [← hg] at hY
  obtain ⟨Y', hY', rfl⟩ := (LieSubalgebra.mem_map _ _ _).1 hY
  change R.adjoint g⁻¹ (R.adjoint g Y') ∈ 𝔥
  rw [adjoint_inv_adjoint]
  exact hY'

/-- `Ad(g)` restricted to `𝔥`, for `Ad(g) 𝔥 = 𝔥`. -/
def cartanAdjoint (hg : R.conjSubalgebra g 𝔥 = 𝔥) : 𝔥 →ₗ[ℝ] 𝔥 where
  toFun Y := ⟨R.adjoint g Y, adjoint_mem_of_conjSubalgebra_eq hg Y.2⟩
  map_add' Y Y' := Subtype.ext (by simp)
  map_smul' c Y := Subtype.ext (by simp)

/-- `Ad(g)⁻¹` restricted to `𝔥`, for `Ad(g) 𝔥 = 𝔥`. -/
def cartanAdjointInv (hg : R.conjSubalgebra g 𝔥 = 𝔥) : 𝔥 →ₗ[ℝ] 𝔥 where
  toFun Y := ⟨R.adjoint g⁻¹ Y, adjoint_inv_mem_of_conjSubalgebra_eq hg Y.2⟩
  map_add' Y Y' := Subtype.ext (by simp)
  map_smul' c Y := Subtype.ext (by simp)

@[simp] theorem coe_cartanAdjoint (hg : R.conjSubalgebra g 𝔥 = 𝔥) (Y : 𝔥) :
    ((cartanAdjoint hg Y : 𝔥) : R.lieAlgebra) = R.adjoint g Y :=
  rfl

@[simp] theorem coe_cartanAdjointInv (hg : R.conjSubalgebra g 𝔥 = 𝔥) (Y : 𝔥) :
    ((cartanAdjointInv hg Y : 𝔥) : R.lieAlgebra) = R.adjoint g⁻¹ Y :=
  rfl

theorem cartanAdjointInv_cartanAdjoint (hg : R.conjSubalgebra g 𝔥 = 𝔥) (Y : 𝔥) :
    cartanAdjointInv hg (cartanAdjoint hg Y) = Y :=
  Subtype.ext (by rw [coe_cartanAdjointInv, coe_cartanAdjoint, adjoint_inv_adjoint])

theorem cartanAdjoint_cartanAdjointInv (hg : R.conjSubalgebra g 𝔥 = 𝔥) (Y : 𝔥) :
    cartanAdjoint hg (cartanAdjointInv hg Y) = Y :=
  Subtype.ext (by rw [coe_cartanAdjoint, coe_cartanAdjointInv, adjoint_adjoint_inv])

/-! ### The transport of functionals -/

variable (R) in
/-- **The transport** `g · β = β ∘ Ad(g)⁻¹` of an `ℝ`-linear functional `β : 𝔥 → ℂ`, for
`Ad(g) 𝔥 = 𝔥`. -/
def cartanRootTransport (hg : R.conjSubalgebra g 𝔥 = 𝔥) (β : 𝔥 →ₗ[ℝ] ℂ) : 𝔥 →ₗ[ℝ] ℂ :=
  β ∘ₗ cartanAdjointInv hg

theorem cartanRootTransport_apply (hg : R.conjSubalgebra g 𝔥 = 𝔥) (β : 𝔥 →ₗ[ℝ] ℂ) (Y : 𝔥) :
    R.cartanRootTransport hg β Y = β (cartanAdjointInv hg Y) :=
  rfl

theorem cartanRootTransport_apply_cartanAdjoint (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    (β : 𝔥 →ₗ[ℝ] ℂ) (Y : 𝔥) : R.cartanRootTransport hg β (cartanAdjoint hg Y) = β Y := by
  rw [cartanRootTransport_apply, cartanAdjointInv_cartanAdjoint]

theorem cartanRootTransport_add (hg : R.conjSubalgebra g 𝔥 = 𝔥) (α β : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanRootTransport hg (α + β) = R.cartanRootTransport hg α + R.cartanRootTransport hg β :=
  LinearMap.add_comp _ _ _

theorem cartanRootTransport_neg (hg : R.conjSubalgebra g 𝔥 = 𝔥) (β : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanRootTransport hg (-β) = -R.cartanRootTransport hg β :=
  LinearMap.neg_comp _ _

theorem cartanRootTransport_zero (hg : R.conjSubalgebra g 𝔥 = 𝔥) :
    R.cartanRootTransport hg 0 = 0 :=
  LinearMap.zero_comp _

theorem cartanRootTransport_injective (hg : R.conjSubalgebra g 𝔥 = 𝔥) :
    Function.Injective (R.cartanRootTransport hg) := by
  intro α β h
  ext Y
  have := LinearMap.congr_fun h (cartanAdjoint hg Y)
  rwa [cartanRootTransport_apply_cartanAdjoint, cartanRootTransport_apply_cartanAdjoint] at this

theorem cartanRootTransport_surjective (hg : R.conjSubalgebra g 𝔥 = 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanRootTransport hg (α ∘ₗ cartanAdjoint hg) = α := by
  ext Y
  simp only [cartanRootTransport_apply, LinearMap.comp_apply, cartanAdjoint_cartanAdjointInv]

/-- `α = g · β` exactly when `α(Ad(g) Y') = β(Y')` for all `Y' ∈ 𝔥`, in the form used by
`IsConjugatePositiveSystem`. -/
theorem eq_cartanRootTransport_iff (hg : R.conjSubalgebra g 𝔥 = 𝔥) (α β : 𝔥 →ₗ[ℝ] ℂ) :
    α = R.cartanRootTransport hg β ↔
      ∀ Y Y' : 𝔥, (Y : R.lieAlgebra) = R.adjoint g (Y' : R.lieAlgebra) → α Y = β Y' := by
  constructor
  · rintro rfl Y Y' hY
    have : Y = cartanAdjoint hg Y' := Subtype.ext hY
    rw [this, cartanRootTransport_apply_cartanAdjoint]
  · intro h
    ext Y
    rw [cartanRootTransport_apply]
    exact h Y (cartanAdjointInv hg Y) (by rw [coe_cartanAdjointInv, adjoint_adjoint_inv])

open Classical in
/-- **Conjugate positive systems are images under the transport.** -/
theorem isConjugatePositiveSystem_iff_eq_image {n : R.zeroGroup}
    (hg : R.conjSubalgebra (n : G) 𝔥 = 𝔥) (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    R.IsConjugatePositiveSystem 𝔥 n P P' ↔ P' = P.image (R.cartanRootTransport hg) := by
  constructor
  · intro h
    ext α
    rw [h α, Finset.mem_image]
    constructor
    · rintro ⟨β, hβ, hαβ⟩
      exact ⟨β, hβ, ((eq_cartanRootTransport_iff hg α β).2 hαβ).symm⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨β, hβ, (eq_cartanRootTransport_iff hg _ β).1 rfl⟩
  · rintro rfl α
    rw [Finset.mem_image]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨β, hβ, (eq_cartanRootTransport_iff hg _ β).1 rfl⟩
    · rintro ⟨β, hβ, hαβ⟩
      exact ⟨β, hβ, ((eq_cartanRootTransport_iff hg α β).2 hαβ).symm⟩

/-! ### Root spaces and root characters -/

/-- `Ad(g)` maps the root space of `β` into that of `g · β`. -/
theorem complexAdjoint_mem_cartanRootSpace_transport (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    {β : 𝔥 →ₗ[ℝ] ℂ} {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace 𝔥 β) :
    R.complexAdjoint g X ∈ R.cartanRootSpace 𝔥 (R.cartanRootTransport hg β) := by
  rw [mem_cartanRootSpace] at hX ⊢
  intro Y
  have hY : (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) =
      R.complexAdjoint g ((1 : ℂ) ⊗ₜ[ℝ] ((cartanAdjointInv hg Y : 𝔥) : R.lieAlgebra)) := by
    rw [complexAdjoint_tmul, coe_cartanAdjointInv, adjoint_adjoint_inv]
  rw [hY, ← LieEquiv.map_lie, hX, map_smul, cartanRootTransport_apply]

/-- `Ad(g)⁻¹` maps the root space of `g · β` into that of `β`. -/
theorem complexAdjoint_inv_mem_cartanRootSpace (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    {β : 𝔥 →ₗ[ℝ] ℂ} {X : R.complexLieAlgebra}
    (hX : X ∈ R.cartanRootSpace 𝔥 (R.cartanRootTransport hg β)) :
    R.complexAdjoint g⁻¹ X ∈ R.cartanRootSpace 𝔥 β := by
  rw [mem_cartanRootSpace] at hX ⊢
  intro Y
  have hY : (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) =
      R.complexAdjoint g⁻¹ ((1 : ℂ) ⊗ₜ[ℝ] ((cartanAdjoint hg Y : 𝔥) : R.lieAlgebra)) := by
    rw [complexAdjoint_tmul, coe_cartanAdjoint, adjoint_inv_adjoint]
  rw [hY, ← LieEquiv.map_lie, hX, map_smul, cartanRootTransport_apply_cartanAdjoint]

/-- **`Ad(g)` maps the root space of `β` onto that of `g · β`.** -/
theorem map_cartanRootSpace_transport (hg : R.conjSubalgebra g 𝔥 = 𝔥) (β : 𝔥 →ₗ[ℝ] ℂ) :
    (R.cartanRootSpace 𝔥 β).map
        ((R.complexAdjoint g).toLinearEquiv : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra) =
      R.cartanRootSpace 𝔥 (R.cartanRootTransport hg β) := by
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact complexAdjoint_mem_cartanRootSpace_transport hg hX
  · intro X hX
    exact ⟨R.complexAdjoint g⁻¹ X, complexAdjoint_inv_mem_cartanRootSpace hg hX,
      complexAdjoint_complexAdjoint_inv g X⟩

/-- **Transport of root characters**: `ξ_{g·β}(g h g⁻¹) = ξ_β(h)`. -/
theorem cartanRootCharacter_transport (hg : R.conjSubalgebra g 𝔥 = 𝔥) (β : 𝔥 →ₗ[ℝ] ℂ)
    (h h' : R.cartanSubgroup 𝔥)
    (hh' : ((h' : R.zeroGroup) : G) = g * ((h : R.zeroGroup) : G) * g⁻¹) :
    R.cartanRootCharacter 𝔥 (R.cartanRootTransport hg β) h' = R.cartanRootCharacter 𝔥 β h := by
  apply Units.ext
  change LinearMap.det (R.cartanRootAction 𝔥 (R.cartanRootTransport hg β) h') =
    LinearMap.det (R.cartanRootAction 𝔥 β h)
  let e := (R.complexAdjoint g).toLinearEquiv.ofSubmodules (R.cartanRootSpace 𝔥 β)
    (R.cartanRootSpace 𝔥 (R.cartanRootTransport hg β)) (map_cartanRootSpace_transport hg β)
  have key : R.cartanRootAction 𝔥 (R.cartanRootTransport hg β) h' =
      (e : R.cartanRootSpace 𝔥 β →ₗ[ℂ] R.cartanRootSpace 𝔥 (R.cartanRootTransport hg β)) ∘ₗ
        R.cartanRootAction 𝔥 β h ∘ₗ
          (e.symm : R.cartanRootSpace 𝔥 (R.cartanRootTransport hg β) →ₗ[ℂ]
            R.cartanRootSpace 𝔥 β) := by
    apply LinearMap.ext
    intro X
    obtain ⟨Y, rfl⟩ := e.surjective X
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change R.complexAdjoint ((h' : R.zeroGroup) : G) (R.complexAdjoint g (Y : R.complexLieAlgebra))
      = R.complexAdjoint g (R.complexAdjoint ((h : R.zeroGroup) : G) (Y : R.complexLieAlgebra))
    rw [hh', ← complexAdjoint_mul_apply, ← complexAdjoint_mul_apply,
      show g * ((h : R.zeroGroup) : G) * g⁻¹ * g = g * ((h : R.zeroGroup) : G) by group]
  rw [key, LinearMap.det_conj]

/-! ### Roots and positive systems -/

theorem cartanRootSpace_transport_eq_bot_iff (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    (β : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanRootSpace 𝔥 (R.cartanRootTransport hg β) = ⊥ ↔ R.cartanRootSpace 𝔥 β = ⊥ := by
  rw [← map_cartanRootSpace_transport hg β, Submodule.map_eq_bot_iff]

theorem isCartanRoot_transport_iff (hg : R.conjSubalgebra g 𝔥 = 𝔥) (β : 𝔥 →ₗ[ℝ] ℂ) :
    R.IsCartanRoot 𝔥 (R.cartanRootTransport hg β) ↔ R.IsCartanRoot 𝔥 β := by
  unfold IsCartanRoot
  have hz : R.cartanRootTransport hg β ≠ 0 ↔ β ≠ 0 :=
    ⟨fun h hb => h (by rw [hb, cartanRootTransport_zero]),
      fun h ht => h (cartanRootTransport_injective hg (by rw [ht, cartanRootTransport_zero]))⟩
  simp only [ne_eq, cartanRootSpace_transport_eq_bot_iff] at hz ⊢
  rw [hz]

theorem isImaginaryCartanRoot_transport_iff (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    (β : 𝔥 →ₗ[ℝ] ℂ) :
    R.IsImaginaryCartanRoot 𝔥 (R.cartanRootTransport hg β) ↔ R.IsImaginaryCartanRoot 𝔥 β := by
  unfold IsImaginaryCartanRoot
  rw [isCartanRoot_transport_iff]
  refine and_congr_right fun _ => ⟨fun h Y => ?_, fun h Y => ?_⟩
  · rw [← cartanRootTransport_apply_cartanAdjoint hg β Y]
    exact h _
  · rw [cartanRootTransport_apply]
    exact h _

open Classical in
theorem mem_image_cartanRootTransport_iff (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (β : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanRootTransport hg β ∈ P.image (R.cartanRootTransport hg) ↔ β ∈ P :=
  (cartanRootTransport_injective hg).mem_finset_image

open Classical in
/-- **The transport of a positive system is a positive system.** -/
theorem isCartanPositiveSystem_image_transport (hg : R.conjSubalgebra g 𝔥 = 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P) :
    R.IsCartanPositiveSystem 𝔥 (P.image (R.cartanRootTransport hg)) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨fun α => ?_, ?_, ?_⟩
  · rw [← cartanRootTransport_surjective hg α, isCartanRoot_transport_iff, h1,
      ← cartanRootTransport_neg, mem_image_cartanRootTransport_iff,
      mem_image_cartanRootTransport_iff]
  · intro α hα
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hα
    rw [← cartanRootTransport_neg, mem_image_cartanRootTransport_iff]
    exact h2 β hβ
  · intro α hα α' hα'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hα
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.1 hα'
    rw [← cartanRootTransport_add, isCartanRoot_transport_iff, mem_image_cartanRootTransport_iff]
    exact h3 β hβ β' hβ'

end RealReductiveGroup

end Langlands.RealReductive
