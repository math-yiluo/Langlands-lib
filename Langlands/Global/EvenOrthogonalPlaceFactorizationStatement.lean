import Langlands.Global.EvenOrthogonalPlaceMeasureExistenceStatement
import Langlands.Global.AdelicIntertwiningCocycleStatement

/-!
# Integral factorization of the even special orthogonal intertwining operator

The integral form of Arthur, *The endoscopic classification of representations*,
§2.3, pp. 82 and 85, (2.3.7) and (2.3.13)–(2.3.14).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord)

attribute [local instance] FinitePlaceData.hp

set_option maxHeartbeats 500000 in
/-- Same-Levi factorization for sufficiently regular parameters. Integrate
first at finite places away from `u`, then at infinity and finally at `u`. -/
def EvenOrthogonalPlaceFactorizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)
    (c : EvenOrthogonal.Cuts m) (e e' : Coord m → ℤ)
    (he : IsChamberWeight K m d True c e) (he' : IsChamberWeight K m d True c e')
    (A : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (groupScheme K m d True).X.hom]
    (a : A.toGrp ⟶ standardLevi K m d True c)
    (r : ParabolicRootPresentation (chamberParabolicHom K m d True e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive (groupScheme K m d True) →
    IsParabolicSubgroup (chamberParabolicHom K m d True e) →
    IsRationalLeviSubgroup (chamberLeviHom he) →
    IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K m d True e)) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K m d True e) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K m d True e') →
    ∀ (𝒦 : Subgroup (AdelicGroupPoints K (groupScheme K m d True)))
      (hK : IsIwasawaCompact (chamberParabolicHom K m d True e) 𝒦)
      (hK' : IsIwasawaCompact (chamberParabolicHom K m d True e') 𝒦) {N dim : ℕ}
      (rho : MatrixRepresentation (groupScheme K m d True) (Fin N))
      (hsmooth : SmoothOfRelativeDimension dim (groupScheme K m d True).X.hom)
      (hcalc : AdelicDifferentialCommutator K (groupScheme K m d True) hsmooth)
      (φ : AdelicGroupPoints K (groupScheme K m d True) → ℂ),
      IsMaximalCompactSubgroup K (groupScheme K m d True) 𝒦 → IsClosedSubgroup rho →
      IsAutomorphicFunctionOn K (groupScheme K m d True) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K m d True e) (chamberUnipotentHom K m d True e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (groupScheme K m d True)).toMonoidHom) rho φ →
    ∀ (u : FinitePlace K) (U : FinitePlaceData d u)
      (D : ∀ v : FinitePlace K, FinitePlaceData d v)
      (mu_inf : @Measure (AwayQuotient K m d e e' (archimedeanSubgroup K m d)) (borel _))
      (mu_fin : @Measure (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) (borel _)),
      IsPinnedAwayMeasure u D he he' mu_fin →
      IsFubiniCompatible u U he he' mu_inf mu_fin →
      letI : MeasurableSpace (LocalQuotient U he he') := borel _
      letI : MeasurableSpace (AwayQuotient K m d e e' (archimedeanSubgroup K m d)) := borel _
      letI : MeasurableSpace (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) := borel _
      ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        ∀ x : AdelicGroupPoints K (evenSO K m d),
          sameLeviIntertwiningOperator he he' hK hK' φ lam x =
            hK'.heightPower
                (-weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) x *
              weylQuotientIntegral (finitePlaceEmbedding (m := m) U)
                (localChamberMeasure U he he')
                (weylQuotientIntegral (archimedeanSubgroup K m d).subtype mu_inf
                  (weylQuotientIntegral (finiteAwaySubgroup K m d u).subtype mu_fin
                    (hK.parameterTwist φ lam))) x

end Langlands.Global.EvenOrthogonalGroupScheme
