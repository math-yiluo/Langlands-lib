import Langlands.Ngo.CompletedWeightedMass

/-! # Transport of a specified local dual parameter -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting
open Endoscopy.LocalDuality
universe u

/-- Two dual parameters agree on the cocharacters of the same finite splitting field. -/
def SameFiniteParameter (F E K K' : Type u) [Field F] [Field E] [Field K] [Field K']
    [Algebra F E] [Algebra F K] [Algebra F K'] [Algebra E K] [Algebra E K']
    [IsScalarTower F E K] [IsScalarTower F E K'] (T : CommGroupScheme (Spec (.of F)))
    (ξ : fixedDual (torusAction F K T)) (ξ' : fixedDual (torusAction F K' T)) : Prop :=
  ∀ ν, ξ'.val (ofAdd (cocharacterLattice.towerExtension F E K' T ν)) =
       ξ.val (ofAdd (cocharacterLattice.towerExtension F E K T ν))

/-- The fixed dual parameter transports uniquely in common splitting coordinates,
and evaluation on orbit cohomology is unchanged. -/
def OrbitCupChangeStatement : Prop :=
  ∀ (F E K K' : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Field K] [Field K']
    [Algebra F E] [Algebra F K] [Algebra F K'] [Algebra E K] [Algebra E K']
    [IsScalarTower F E K] [IsScalarTower F E K'] [IsSepClosure F K] [IsSepClosure F K']
    [FiniteDimensional F E] [IsGalois F E] (T : CommGroupScheme (Spec (.of F))),
    IsTorus T.toGrp → IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (e : K ≃ₐ[F] K'), (∀ x, e (algebraMap E K x) = algebraMap E K' x) →
    ∀ (r : TorusH1 F K T ≃* TorusH1 F K' T), CarriesOrbitCocycles e T r →
    ∀ ξ : fixedDual (torusAction F K T),
      (∃! ξ', SameFiniteParameter F E K K' T ξ ξ') ∧
      ∀ ξ', SameFiniteParameter F E K K' T ξ ξ' → ∀ y v,
        HasTorusValue F K T ξ y v ↔ HasTorusValue F K' T ξ' (r y) v

end Langlands.Ngo.Counting
