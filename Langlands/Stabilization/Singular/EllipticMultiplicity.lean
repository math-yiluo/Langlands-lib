import Langlands.Stabilization.Singular.CentralizerCount
import Langlands.Stabilization.Singular.RelativeRatio
import Langlands.Stabilization.Elliptic.AdelicFibre

/-! # The rational multiplicity in the elliptic orbital expansion -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open Elliptic
open scoped QuotientGroup CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The instance of reductive Hasse duality used for a cocenter quotient. -/
def CocenterHasseDuality {F : Type} [Field F] [NumberField F]
    {G I D : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hI : IsConnectedReductive I) (i : I ⟶ G) (d : D ⟶ G) : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ T.toGrp) (hT : IsTorus T.toGrp),
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q →
    ∃ (eG : NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ)
      (eI : NumberFieldHasseKernel F I ≃ AddChar (DualCentreSha hI) ℂ)
      (eT : NumberFieldHasseKernel F T.toGrp ≃
        AddChar (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) ℂ),
      TorusTargetHasseDuality hG hI hT i q eG eI eT

/-- The fibre at an elliptic rational point, with the multiplicity in the real
normalization used for adelic regrouping. -/
def EllipticMultiplicityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G I D : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (hI : IsConnectedReductive I) (d : D ⟶ G),
    IsDerivedSubgroup d → IsSimplyConnected D →
    ∀ (z : GeometricClass F G) (x : SectionPoints F G)
      (hx : ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) = z) (i : I ⟶ G),
      (G.pointCentralizer x).IsRepresentedBy i → IsElliptic hI hG i →
      CocenterHasseDuality hG hI i d →
      let R := NumberFieldHasseKernel.Relative (F := F) i
      let B := {c : RationalClasses F G z //
        localize F G z c = localize F G z (rationalClass F G z x hx)}
      let K := kottwitzGroup hI hG i
      let C := DualCentreSha hI ⧸ (dualCentreShaMap hI hG i).range
      Finite B ∧ Finite R ∧ Finite K ∧ Nonempty (B ≃ AddChar C ℂ) ∧
      Nat.card B = Nat.card R ∧
      (Nat.card B : ℚ) / Nat.card K = relativeTamagawa hG / relativeTamagawa hI ∧
      (relativeTamagawa hI : ℝ) * Nat.card R = (relativeTamagawa hG : ℝ) * Nat.card K

end Langlands.Stabilization.Singular
