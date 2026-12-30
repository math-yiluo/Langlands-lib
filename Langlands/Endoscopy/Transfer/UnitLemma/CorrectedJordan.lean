import Langlands.Endoscopy.Transfer.UnitLemma.CompactJordan
import Langlands.Endoscopy.Transfer.UnitLemma.FiniteCorrection
import Langlands.Endoscopy.Weighted.FinitePinnedChart
import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Rational Jordan factors of compact twisted points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel SemidirectProduct
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer Weighted CharZeroLocalField
universe u

set_option maxHeartbeats 800000

/-- The actual chart over the finite field of definition of the correction.
The component group carries the discrete topology. -/
def CorrectedJordan {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] (α : G ≅ G) (τ : Aut G)
    (E : Type u) [Field E] [Algebra F E] (y : rationalPoints (baseChanged F E G))
    (b : ℕ) : Prop :=
  letI : TopologicalSpace E := moduleTopology F E
  letI : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
  letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  letI : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
    rationalPointTopology E (baseChanged F E G).X
  letI : TopologicalSpace (Subgroup.zpowers τ) := ⊥
  let φ := chartAction E τ
  let A := rationalPoints (baseChanged F E G) ⋊[φ] Subgroup.zpowers τ
  let B := rationalTwist α
  let i := chartInclusion E G φ
  let j := twistedChart E G φ B 1 y (chartGenerator τ)
  let p := residueChar F
  let R := IsTwistedJordan p B j
  IsPinnedChart E G φ B 1 y (chartGenerator τ) p (orderOf τ) b ∧
  IsTopologicalGroup A ∧ T2Space A ∧ TwistedRealization B i j ∧
  ∀ δ, Weighted.IsCompactElement (j δ) →
    ∃ ξ g, R δ ξ g ∧ CompactJordanFactors p (j δ) (j ξ) (i g) ∧
      (∀ ξ' g', R δ ξ' g' → ξ = ξ' ∧ g = g') ∧
      (∀ x, R (B.conj x δ) (B.conj x ξ) (x⁻¹ * g * x)) ∧
      (∀ x, x ∈ B.centralizer δ ↔ x ∈ B.centralizer ξ ∧ Commute x g)

/-- Produce the corrected semidirect product realization with rational factors
from a pinning and integral correcting point over the maximal unramified field. -/
def CorrectedJordanStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G), WaldspurgerGroupBound F G →
    ∀ (α : G ≅ G) (τ : Aut G), IsOfFinOrder τ →
    let L := inertiaFixedField F
    let BC := GroupScheme.baseChange (baseMap F L)
    ∀ (P : SplitPinning (baseChanged F L G)) (a : P.Iso P),
      a.groupIso = BC.mapIso τ.asIso →
      ∀ t ∈ M.baseChangeUnramified.integralPoints,
        a.groupIso = BC.mapIso α ≪≫ (baseChanged F L G).innerIso t →
        (∀ σ, rationalConjugate F L G σ t * t⁻¹ ∈
          (corootPoints P).map (rationalPoints.map P.inclusion)) →
        ∃ (E : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F E)
          (_ : IsGalois F E) (hE : E ≤ L) (y : rationalPoints (baseChanged F E G)),
          G.affinePointMap (CommAlgCat.ofHom (IntermediateField.inclusion hE))
            (baseChangeCoeffEquiv F E G y) = baseChangeCoeffEquiv F L G t ∧
          (GroupScheme.baseChange (baseMap F E)).mapIso τ.asIso =
            (GroupScheme.baseChange (baseMap F E)).mapIso α ≪≫ (baseChanged F E G).innerIso y ∧
          IntegralCorrectionPoint M E y ∧
          CorrectedJordan α τ E y (Nat.card P.rootDatum.weylGroup)

end Langlands.Endoscopy.Transfer.UnitLemma
