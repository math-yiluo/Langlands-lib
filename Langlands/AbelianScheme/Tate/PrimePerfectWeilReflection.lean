import Langlands.AbelianScheme.Tate.WeilPrimeLocalizedIso
import Langlands.AbelianScheme.PrimeToPDual

/-! # Reflecting prime Weil self-duality to a localized isomorphism -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.FiniteEtale

variable (P : Prerequisites.{u}) {S : Scheme.{u}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
  [ConnectedSpace S] {A : AbelianScheme S} (W : DualWitness A)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (p : ℕ) [Fact p.Prime] (htor : TorsionFiniteEtaleStatement.{u})
  (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Spec (.of Ω) ⟶ S)

local notation "T" => Over.mk s
local notation "DA" => W.dual P

variable (e : Rationalization.of A ≅ Rationalization.of (W.dual P))
  (he : ∀ y : Tate.PrimeAdic.Rational A (Over.mk s) p,
    (∀ x : Tate.PrimeAdic.Integral A (Over.mk s) p,
      primeRationalWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
        W.evaluation compatibility (Over.mk s) p e.hom
        (Tate.PrimeAdic.toRational A (Over.mk s) p x) y ∈
        LinearMap.range (TateTwist.toRational Γ(Spec (.of Ω), ⊤) p)) ↔
      y ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp (Over.mk s) p)

/-- If the prime Tate lattice is self-dual for the Weil form along a
rational isomorphism to a dual, the rational isomorphism lifts to a
localized isomorphism. -/
def DualWitness.primeToPIsoOfSelfDualWeil :
    (CoefficientExtension.of A : PrimeToPCategory p S) ≅ CoefficientExtension.of DA :=
  Tate.PrimeAdic.primeToPIsoOfRationalIso p htor hu s e fun y => by
    change Tate.PrimeAdic.rationalHomMap T p e.hom y ∈
        GroupScheme.Tate.PrimeAdic.integralImage (DA).toGrp T p ↔
      y ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p
    exact (primeRationalWeilAlongHom0BilinearMap_integral_iff
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability W.hasDual W.inverseBundle W.evaluation compatibility p P.square P.universality
      W.geometry hu s e.hom y).symm.trans (he y)

/-- The lift recovers the original rational homomorphism to the dual. -/
@[simp] theorem DualWitness.homPToHom0_primeToPIsoOfSelfDualWeil_hom :
    homPToHom0 p A DA (W.primeToPIsoOfSelfDualWeil P compatibility p htor hu s e he).hom =
      e.hom :=
  Tate.PrimeAdic.homPToHom0_primeToPIsoOfRationalIso_hom p htor hu s e _

end Langlands.AbelianScheme.PolarizedFiniteLevel
