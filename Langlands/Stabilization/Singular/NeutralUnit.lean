import Langlands.Stabilization.Singular.IntegralConjugacy
import Langlands.Stabilization.Singular.HyperspecialUnit
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Hyperspecial orbital integrals over the neutral centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj ValuativeRel Classical

namespace Langlands.Stabilization.Singular
open GroupScheme Endoscopy.Weighted Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false
universe u

/-- Value with arbitrary compatible measures and with the normalization of §7.2. -/
def UnitOrbitalValue {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P]
    (K : Subgroup P) (g y : P) (J : Subgroup P)
    (hJ : J ≤ twistedCentralizer (MonoidHom.id P) y) : Prop :=
  ∀ [MeasurableSpace P] [BorelSpace P] [MeasurableSpace J] [BorelSpace J]
    [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
    (dg : Measure P) [dg.IsHaarMeasure] [dg.Regular]
    (dj : Measure J) [dj.IsHaarMeasure] [dj.Regular] [dj.IsMulRightInvariant]
    (ν : Measure (LeftQuotient J)), IsCompatible J dg dj ν →
    let Φ := Local.conjugationOrbit y (H := J) (by rwa [← twistedCentralizer_id])
      ((K : Set P).indicator (fun _ => 1))
    let mass := fun t : P => dj {j : J | t⁻¹ * (j : P) * t ∈ K}
    Integrable Φ ν ∧
    (∀ t : P, t⁻¹ * y * t = g → (∫ q, Φ q ∂ν) = ((dg (K : Set P) / mass t).toReal : ℂ)) ∧
    ((¬ ∃ t : P, t⁻¹ * y * t = g) → Φ = 0) ∧
    (dg (K : Set P) = 1 →
      ((∃ t : P, t⁻¹ * y * t = g) → ∃ t : P, t⁻¹ * y * t = g ∧ mass t = 1) →
      (∫ q, Φ q ∂ν) = if ∃ t : P, t⁻¹ * y * t = g then 1 else 0)

/-- Corollary 7.3 on the actual local group, allowing the full centralizer
to be disconnected and identifying the transported neutral subgroup. -/
def NeutralUnitStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    ∀ g : rationalPoints G, IsGoodIntegralPoint M g →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G),
    IsConnectedReductive D → IsClosedSubgroup i → IsNeutralRepresentative (G.pointCentralizer g) i →
    ∀ y : rationalPoints G, StableViaNeutral i g y →
    ∀ (E : GroupScheme (Spec (CommRingCat.of F))) (e : E ⟶ G),
    IsClosedSubgroup e → IsNeutralRepresentative (G.pointCentralizer y) e →
    let J := (rationalPoints.map e).range
    IsClosed (J : Set (rationalPoints G)) ∧
    (∀ t : rationalPoints G, t⁻¹ * y * t = g → ∀ z : rationalPoints G,
      z ∈ (rationalPoints.map i).range ↔ t * z * t⁻¹ ∈ J) ∧
    ∃ hJ : J ≤ twistedCentralizer (MonoidHom.id _) y, UnitOrbitalValue M.integralPoints g y J hJ

end Langlands.Stabilization.Singular
