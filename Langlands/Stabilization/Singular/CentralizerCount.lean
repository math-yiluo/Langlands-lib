import Langlands.Stabilization.Singular.DualCentre
import Langlands.Shimura.PEL.HarrisKottwitzAdelicConjugateClasses
import Langlands.Endoscopy.LocalDuality.CocenterClasses
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Rational multiplicity in a singular adelic conjugacy class -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open CategoryTheory.MonoidalCategory
open scoped QuotientGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The part of reductive Hasse duality needed for the two homomorphisms
with commutative target. Neither the centralizer square nor its kernel is an input. -/
def TorusTargetHasseDuality {F : Type} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hI : IsConnectedReductive I) (hT : IsTorus T.toGrp)
    (i : I ⟶ G) (q : G ⟶ T.toGrp)
    (eG : NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ)
    (eI : NumberFieldHasseKernel F I ≃ AddChar (DualCentreSha hI) ℂ)
    (eT : NumberFieldHasseKernel F T.toGrp ≃
      AddChar (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) ℂ) : Prop :=
  let ht := hT.isConnectedReductive_of_fieldSplitting
  Finite (DualCentreSha hG) ∧ Finite (DualCentreSha hI) ∧ Finite (DualCentreSha ht) ∧
  eG NumberFieldHasseKernel.trivial = 1 ∧ eI NumberFieldHasseKernel.trivial = 1 ∧
  eT NumberFieldHasseKernel.trivial = 1 ∧
  (∀ a b, eT (NumberFieldHasseKernel.map q a) b = eG a (dualCentreShaMap hG ht q b)) ∧
  (∀ a b, eT (NumberFieldHasseKernel.map (i ≫ q) a) b =
    eI a (dualCentreShaMap hI ht (i ≫ q) b))

/-- Kottwitz (9.6.2)–(9.6.3) with the rational centralizer before transport to
the quasi-split form. The conclusion includes the comparison for the inclusion. -/
def CentralizerCountStatement (F : Type) [Field F] [NumberField F]
    (G I D : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (hI : IsConnectedReductive I)
    (x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) (i : I ⟶ G)
    (d : D ⟶ G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (q : G ⟶ T.toGrp) : Prop :=
  (G.pointCentralizer x).IsRepresentedBy i → IsDerivedSubgroup d → IsSimplyConnected D →
  RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q →
  ∀ (eG : NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ)
    (eI : NumberFieldHasseKernel F I ≃ AddChar (DualCentreSha hI) ℂ)
    (eT : NumberFieldHasseKernel F T.toGrp ≃
      AddChar (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) ℂ),
    TorusTargetHasseDuality hG hI hT i q eG eI eT →
    let C := DualCentreSha hI ⧸ (dualCentreShaMap hI hG i).range
    (∀ a b, eG (NumberFieldHasseKernel.map i a) b = eI a (dualCentreShaMap hI hG i b)) ∧
    Nonempty (NumberFieldHasseKernel.Relative (F := F) i ≃ AddChar C ℂ) ∧
    Finite (NumberFieldHasseKernel.Relative (F := F) i) ∧
    Finite (AdelicallyConjugateClasses (F := F) x) ∧
    Nat.card (AdelicallyConjugateClasses (F := F) x) =
      Nat.card (NumberFieldHasseKernel.Relative (F := F) i) ∧
    Nat.card (NumberFieldHasseKernel.Relative (F := F) i) = Nat.card C

end Langlands.Stabilization.Singular
