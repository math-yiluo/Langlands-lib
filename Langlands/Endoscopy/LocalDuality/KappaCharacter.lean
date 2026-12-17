import Langlands.Endoscopy.LocalDuality.TorusRestriction

/-! # The local character determined by a cameral parameter -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Representation Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u v

/-- The fixed point on the dual torus has coordinates `κ` in the chart `L`.
Its character on cohomology is normalized by the local evaluation cup. -/
def IsKappaCharacter (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) {Y : Type v} [AddCommGroup Y]
    (L : Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F K T))
    (κ : Multiplicative Y →* ℂˣ) (χ : TorusH1 F K T →* ℂˣ) : Prop :=
  ∃ ξ : fixedDual (torusAction F K T), (∀ ν : Y, ξ.val (ofAdd (L ν)) = κ (ofAdd ν)) ∧
    ∀ x v, χ x = v ↔ HasTorusValue F K T ξ x v

/-- Duality in equivariant coordinates, including uniqueness for each parameter
and invariance under simultaneous changes of the chart and parameter. -/
def KappaCharacterStatement : Prop :=
  TorusDualityStatement.{u} →
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
  ∀ (Y : Type v) [AddCommGroup Y] (ρ : Representation ℤ (K ≃ₐ[F] K) Y)
    (L : Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F K T)),
    (∀ σ ν, torusAction F K T σ (L ν) = L (ρ σ ν)) →
    (∃! e : Components ρ ≃* (TorusH1 F K T →* ℂˣ),
      ∀ κ : fixedDual ρ, IsKappaCharacter F K T L κ.val (e (component ρ κ))) ∧
    ∀ κ : fixedDual ρ, (∃! χ, IsKappaCharacter F K T L κ.val χ) ∧
      ∀ (q : Y ≃ₗ[ℤ] Y) (L' : Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F K T))
        (κ' : Multiplicative Y →* ℂˣ),
        (∀ ν, L' ν = L (q ν)) → (∀ ν, κ' (ofAdd ν) = κ.val (ofAdd (q ν))) →
        ∀ χ, IsKappaCharacter F K T L' κ' χ ↔ IsKappaCharacter F K T L κ.val χ

end Langlands.Endoscopy.LocalDuality
