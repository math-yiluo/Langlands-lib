import Langlands.Endoscopy.Weighted.CorootCorrection

/-! # Finite unramified coefficients and orders for a corrected twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable
open Weighted CharZeroLocalField
universe u

set_option maxHeartbeats 800000
/-- The correction point is integral for every prolongation of the valuation. -/
def IntegralCorrectionPoint {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel ↥𝒪[F] F G)
    (E : Type u) [Field E] [Algebra F E] (y : rationalPoints (baseChanged F E G)) : Prop :=
  ∀ [ValuativeRel E] [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)],
    y ∈ (M.baseChange ↥𝒪[E] E).integralPoints

/-- An integral correction with Galois differences in the coroot subgroup
has finite unramified coefficients and both orders required in Jordan descent. -/
def FiniteCorrectionStatement : Prop :=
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
        let z := fun σ => rationalConjugate F L G σ t * t⁻¹
        (∀ σ, z σ ∈ (corootPoints P).map (rationalPoints.map P.inclusion)) →
        let b := Nat.card P.rootDatum.weylGroup
        (residueChar F).Coprime (orderOf τ) ∧ 0 < b ∧ (residueChar F).Coprime b ∧
        (∀ σ, z σ ∈ Subgroup.center (rationalPoints (baseChanged F L G)) ∧ z σ ^ b = 1) ∧
        ∃ (E : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F E)
          (_ : IsGalois F E) (hE : E ≤ L) (y : rationalPoints (baseChanged F E G)),
          G.affinePointMap (CommAlgCat.ofHom (IntermediateField.inclusion hE))
            (baseChangeCoeffEquiv F E G y) = baseChangeCoeffEquiv F L G t ∧
          (GroupScheme.baseChange (baseMap F E)).mapIso τ.asIso =
            (GroupScheme.baseChange (baseMap F E)).mapIso α ≪≫ (baseChanged F E G).innerIso y ∧
          (∀ σ : E ≃ₐ[F] E, (rationalConjugate F E G σ y * y⁻¹) ^ b = 1) ∧
          IntegralCorrectionPoint M E y

end Langlands.Endoscopy.Transfer.UnitLemma
