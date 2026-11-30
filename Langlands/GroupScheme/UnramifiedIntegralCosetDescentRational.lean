import Langlands.GroupScheme.UnramifiedIntegralCosetDescent

/-! # Unramified integral coset descent on the points of the base change

The Library's `unramifiedIntegralCosetDescent` (KP Lemma 8.1.4 over the maximal unramified
extension `K` of `F`) is stated for points of `G` with values in `K` and for the integral
coordinate predicate `IntegralModel.HasIntegralCoordinates`. This module restates it for the
rational points of the base change `G_K`, the Galois action `rationalConjugate`, the integral
points of the unramified base change `IntegralModel.baseChangeUnramified` and the extension
`rationalExtend : G(F) → G(K)`, the carriers on which Moy–Prasad groups over `K` are defined.

For a field extension `L / k` and a subgroup `H` of `G(L)`, the predicate
`HasRationalCosetRepresentatives k L G H` says that every `g ∈ G(L)` with `g⁻¹ σ(g) ∈ H` for
all `σ ∈ Aut(L/k)` has a correction `h ∈ H` with `g h ∈ G(k)`. The corollary
`IntegralModel.hasRationalCosetRepresentatives_baseChangeUnramified` records that the integral
points `M(𝒪_K)` of a smooth model with connected special fibre have this property.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme

open GaloisPointComparison

/-- A subgroup `H` of `G(L)` **has rational coset representatives** if every `g ∈ G(L)` such
that `g⁻¹ σ(g) ∈ H` for every `σ ∈ Aut(L/k)` admits `h ∈ H` with `g h` in the image of
`rationalExtend k L G : G(k) → G(L)`. When `H` is stable under `Aut(L/k)`, this says that every
coset `g H` fixed by `Aut(L/k)` contains a point of `G(k)`. -/
def HasRationalCosetRepresentatives (k L : Type u) [Field k] [Field L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k)))
    (H : Subgroup (rationalPoints (baseChanged k L G))) : Prop :=
  ∀ g : rationalPoints (baseChanged k L G),
    (∀ σ : L ≃ₐ[k] L, g⁻¹ * rationalConjugate k L G σ g ∈ H) →
      ∃ h ∈ H, g * h ∈ (rationalExtend k L G).range

end Langlands.GroupScheme

namespace Langlands.GroupScheme.IntegralModel

open Langlands.LocalGalois.Separable GaloisPointComparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  (M : IntegralModel 𝒪[F] F G)

/-- **Unramified integral coset descent on rational points.** Let `M` be a smooth model of `G`
over `𝒪[F]` with connected special fibre and `K = inertiaFixedField F`. If `g ∈ G(K)` satisfies
`g⁻¹ σ(g) ∈ M(𝒪_K)` for every `σ ∈ Aut(K/F)`, then `g h ∈ G(F)` for some `h ∈ M(𝒪_K)`. -/
theorem exists_mem_baseChangeUnramified_integralPoints_mul_mem_range (hM : M.IsSmooth)
    (hconn : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] 𝓀[F])).obj M.group).X.left)
    (g : rationalPoints (baseChanged F (inertiaFixedField F) G))
    (hg : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      g⁻¹ * rationalConjugate F (inertiaFixedField F) G σ g ∈
        M.baseChangeUnramified.integralPoints) :
    ∃ h ∈ M.baseChangeUnramified.integralPoints,
      g * h ∈ (rationalExtend F (inertiaFixedField F) G).range := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hx : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      M.HasIntegralCoordinates (inertiaFixedField F)
        ((baseChangeCoeffEquiv F (inertiaFixedField F) G g)⁻¹ *
          GaloisPoint.conjugate F (inertiaFixedField F) G σ
            (baseChangeCoeffEquiv F (inertiaFixedField F) G g)) := by
    intro σ
    rw [← M.mem_baseChangeUnramified_integralPoints_iff, ← baseChangeCoeffEquiv_rationalConjugate,
      ← map_inv, ← map_mul, MulEquiv.symm_apply_apply]
    exact hg σ
  obtain ⟨g₀, h, hh, hgh⟩ := unramifiedIntegralCosetDescent F G M hM hconn
    (baseChangeCoeffEquiv F (inertiaFixedField F) G g) hx
  refine ⟨(baseChangeCoeffEquiv F (inertiaFixedField F) G).symm h,
    (M.mem_baseChangeUnramified_integralPoints_iff h).mpr hh, g₀, ?_⟩
  apply (baseChangeCoeffEquiv F (inertiaFixedField F) G).injective
  rw [baseChangeCoeffEquiv_rationalExtend, map_mul, MulEquiv.apply_symm_apply]
  exact hgh

/-- The integral points `M(𝒪_K)` of a smooth model with connected special fibre, over the maximal
unramified extension `K = inertiaFixedField F`, have rational coset representatives. -/
theorem hasRationalCosetRepresentatives_baseChangeUnramified (hM : M.IsSmooth)
    (hconn : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] 𝓀[F])).obj M.group).X.left) :
    HasRationalCosetRepresentatives F (inertiaFixedField F) G
      M.baseChangeUnramified.integralPoints :=
  fun g hg => M.exists_mem_baseChangeUnramified_integralPoints_mul_mem_range hM hconn g hg

end Langlands.GroupScheme.IntegralModel
