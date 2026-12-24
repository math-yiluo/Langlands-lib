import Langlands.Ngo.OrdinaryCosetMass

/-! # Integral Kostant basepoints for the ordinary comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisCocycle
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
universe u i y

/-- The orbit model is reductive, its distinguished point is integral, and the
identity coset is Frobenius-fixed with positive stable mass at finite groupoids. -/
def IntegralKostantOrbit {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {J : CommGroupScheme (Spec (.of F))}
    (d : ReductiveLieOrbit J) : Prop :=
  IsReductive d.model.group ∧ d.point ∈ d.model.integralLiePoints d.integralLie d.lie ∧
  ∀ (M : IntegralModel ↥𝒪[F] F J.toGrp) (L : Type u) [Field L] [ValuativeRel L]
    [Algebra F L] [ValuativeExtension F L] (ρ : Gal(L/F))
    (hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (A : CosetFibre d M L ρ hρ),
    (∃ m : LieCosets d L, m.val = QuotientGroup.mk (1 : d.G.affinePoints (CommAlgCat.of F L)) ∧
      A.frob m = m) ∧ ∀ h : GroupoidCardinality.IsFinite A.twists, 0 < (stableCard h).re

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra

/-- Both Kostant sections in the ordinary problem provide integral basepoints
and give nonvanishing of the stable masses. -/
def OrdinaryKostantStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y}, IntegralKostantOrbit P.s ∧ IntegralKostantOrbit P.t

end Langlands.Ngo
