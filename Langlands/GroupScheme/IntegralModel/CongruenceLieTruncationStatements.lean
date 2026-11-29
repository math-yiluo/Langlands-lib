import Langlands.GroupScheme.IntegralModel.CongruenceLieTruncationUnramified

/-! # Properties of the congruence–Lie map with a second model in the denominator -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.LocalGalois.Separable Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.IntegralModel

/-- Over a Henselian local domain, the congruence–Lie homomorphism of a smooth model `N`,
projected to the quotient of `L_{N,n}` by its intersection with `L_{M,n}`, is surjective. -/
def TruncatedCongruenceLieSurjectivityStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (M N : IntegralModel R K G) (hN : N.IsSmooth) (n m : ℕ+) (hnm : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n),
    Function.Surjective (truncatedCongruenceLieHom hN hnm hm hL)

/-- Over a Henselian local domain, for smooth models `M`, `N`, a model morphism `M → N`
extending the identity of the generic group and `N_m ⊆ M_n`, the kernel of the projected
congruence–Lie homomorphism of `N` on `N_n` is `M_n`. -/
def TruncatedCongruenceLieKernelStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (M N : IntegralModel R K G) (_φ : M.Hom N (𝟙 G)) (_hM : M.IsSmooth) (hN : N.IsSmooth)
    (n m : ℕ+) (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    (_hP : N.congruenceSubgroupAt m ≤ M.congruenceSubgroupAt n),
    (truncatedCongruenceLieHom hN hnm hm hL).ker =
      (M.congruenceSubgroupAt n).subgroupOf (N.congruenceSubgroupAt n)

section MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "A" => fixedFieldIntegers F

private local instance : Algebra ↥𝒪[F] A :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] A K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F K G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F K))
  infer_instance

/-- Over a nonarchimedean local field `F`, the projected congruence–Lie homomorphisms of
`N` over `𝒪_F` and of its base change over the integers of the separable inertia fixed
field commute with extension of congruence points and with the semilinear extension of
the truncated Lie quotients. -/
def TruncatedCongruenceLieUnramifiedCompatibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (M N : IntegralModel ↥𝒪[F] F G) (hN : N.IsSmooth)
    (n m : ℕ+) (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    (hLK : N.baseChangeUnramified.lieLatticeAt m ≤ M.baseChangeUnramified.lieLatticeAt n),
    (truncatedCongruenceLieHom (M := M.baseChangeUnramified) (N := N.baseChangeUnramified)
        (N.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hN) hnm hm hLK).comp
        (N.unramifiedCongruenceSubgroupExtend n) =
      ((N.unramifiedTruncatedCongruenceLieQuotientMap M n).toAddMonoidHom.toMultiplicative).comp
        (truncatedCongruenceLieHom hN hnm hm hL)

end MaximalUnramified

/-- Surjectivity, the kernel formula and maximal-unramified compatibility of the projected
congruence–Lie homomorphism. -/
def TruncatedCongruenceLiePropertiesStatement : Prop :=
  TruncatedCongruenceLieSurjectivityStatement.{u} ∧
  TruncatedCongruenceLieKernelStatement.{u} ∧
  TruncatedCongruenceLieUnramifiedCompatibilityStatement.{u}

end Langlands.GroupScheme.IntegralModel
