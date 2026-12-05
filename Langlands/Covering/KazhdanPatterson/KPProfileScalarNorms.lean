import Langlands.Covering.KazhdanPatterson.KPProfileJacquetAnnihilator
import Langlands.Covering.KazhdanPatterson.KPUniformBlockScalarRegularity
import Langlands.Group.Center.CommGroup

/-! # Norms of the profile scalars of central elements of the uniform covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction Langlands.Group.Center.centerCommGroup

universe u

section Norms

variable {F : Type u} [Field F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- Two central elements of the uniform covered Levi with the same projection have values of the
same norm under any character of the center: they differ by an element of the central kernel,
which is killed by `n`. -/
theorem norm_centralCharacter_eq_of_projection_eq (hn0 : n ≠ 0)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (t t' : Subgroup.center (kpStandardLevi σ I))
    (h : projection σ ((t : kpStandardLevi σ I) : σ.Extension) =
      projection σ ((t' : kpStandardLevi σ I) : σ.Extension)) :
    ‖(χ t : ℂ)‖ = ‖(χ t' : ℂ)‖ := by
  let c₀ := t⁻¹ * t'
  have hker : ((c₀ : kpStandardLevi σ I) : σ.Extension) ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker]
    change projection σ (((t : kpStandardLevi σ I) : σ.Extension)⁻¹ *
      ((t' : kpStandardLevi σ I) : σ.Extension)) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hcn : c₀ ^ n = 1 := by
    have hpow := σ.ker_projection_pow n rootsOfUnity_pow_self _ hker
    apply Subtype.ext
    apply Subtype.ext
    exact hpow
  have hχc : ‖(χ c₀ : ℂ)‖ = 1 := by
    have h1 : (χ c₀) ^ n = 1 := by rw [← map_pow, hcn, map_one]
    have h2 : ‖(χ c₀ : ℂ)‖ ^ n = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).mp h2
  have ht' : t' = t * c₀ := by
    change t' = t * (t⁻¹ * t')
    rw [mul_inv_cancel_left]
  rw [ht', map_mul, Units.val_mul, norm_mul, hχc, mul_one]

end Norms

section Values

variable {F : Type u} [Field F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (κ : ∀ i : Fin (BlockShape.uniform m d hd).length,
    CentralTwoCocycle (GeneralLinear ((BlockShape.uniform m d hd).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform m d hd) κ H c) σ
    (MonoidHom.id _) ((BlockShape.uniform m d hd).leviEmbedding F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- The product, over a set `S` of blocks, of the central block scalars
`kpUniformBlockScalarCenter` of the uniform covered Levi: the `n`-th powers of the lifted scalar
`a` in the blocks of `S`. -/
def kpUniformBlockScalarProduct (S : Finset (Fin m)) (a : Fˣ) :
    Subgroup.center (kpStandardLevi σ I) :=
  ∏ p ∈ S, kpUniformBlockScalarCenter hd σ κ H c mB p a

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ))

/-- The profile scalar of the central block scalar of block `p` for the block permutation `e`
is the eigenvalue of the block scalar of block `e p`. -/
theorem kpUniformProfileScalar_blockScalarCenter
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) (hnt : Nontrivial τ)
    (a : Fˣ) (z : Fin m → ℂ)
    (hτ : letI := D.topology; ∀ (i : Fin m) (v : τ),
      τ.representation (coveredLeviBlockScalarPower B σ κ H c mB n i a) v = z i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (e : Equiv.Perm (Fin m)) (p : Fin m) :
    kpUniformProfileScalar hd σ χ e (kpUniformBlockScalarCenter hd σ κ H c mB p a) = z (e p) := by
  unfold kpUniformProfileScalar
  rw [MonoidHom.comp_apply, kpUniformCenterConjHom_apply, kpUniformCenterConj_blockScalarCenter]
  exact centralCharacter_kpUniformBlockScalarCenter hd σ κ H c mB D τ hnt (e p) a (z (e p))
    (hτ (e p)) χ hχ

/-- **Norms of profile scalars.** Let a central element `t` of the uniform covered Levi have the
projection of `kpUniformBlockScalarProduct S a`, the product of the central block scalars of the
blocks in `S`. Then the norm of its
profile scalar for the block permutation `e` is the product over `p ∈ S` of the norms of the
eigenvalues `z (e p)`. -/
theorem norm_kpUniformProfileScalar_of_projection_eq_prod (hn0 : n ≠ 0)
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) (hnt : Nontrivial τ)
    (a : Fˣ) (z : Fin m → ℂ)
    (hτ : letI := D.topology; ∀ (i : Fin m) (v : τ),
      τ.representation (coveredLeviBlockScalarPower B σ κ H c mB n i a) v = z i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (e : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (t : Subgroup.center (kpStandardLevi σ I))
    (ht : projection σ ((t : kpStandardLevi σ I) : σ.Extension) =
      projection σ (((kpUniformBlockScalarProduct hd σ κ H c mB S a :
        Subgroup.center (kpStandardLevi σ I)) : kpStandardLevi σ I) : σ.Extension)) :
    ‖kpUniformProfileScalar hd σ χ e t‖ = ∏ p ∈ S, ‖z (e p)‖ := by
  let t₀ := ∏ p ∈ S, kpUniformBlockScalarCenter hd σ κ H c mB p a
  have hproj : projection σ ((t : kpStandardLevi σ I) : σ.Extension) =
      projection σ ((t₀ : kpStandardLevi σ I) : σ.Extension) := ht
  let hg := kpUniformPermutationLift_normalizes_standard hd σ e
  have hconj : projection σ (((kpUniformCenterConj hd σ hg t : kpStandardLevi σ I)) : σ.Extension) =
      projection σ (((kpUniformCenterConj hd σ hg t₀ : kpStandardLevi σ I)) : σ.Extension) := by
    rw [coe_kpUniformCenterConj, coe_kpUniformCenterConj, map_mul, map_mul, map_mul, map_mul,
      hproj]
  unfold kpUniformProfileScalar
  rw [MonoidHom.comp_apply, kpUniformCenterConjHom_apply,
    norm_centralCharacter_eq_of_projection_eq hd σ hn0 χ _ _ hconj]
  have hprod : kpUniformCenterConj hd σ hg t₀ =
      ∏ p ∈ S, kpUniformBlockScalarCenter hd σ κ H c mB (e p) a := by
    rw [← kpUniformCenterConjHom_apply hd σ hg, map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [kpUniformCenterConjHom_apply, kpUniformCenterConj_blockScalarCenter]
  rw [hprod, map_prod, Units.coe_prod, norm_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [centralCharacter_kpUniformBlockScalarCenter hd σ κ H c mB D τ hnt (e p) a (z (e p))
    (hτ (e p)) χ hχ]

end Values

end Langlands.KazhdanPatterson
