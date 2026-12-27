import Langlands.Stabilization.Geometric.UnipotentIdentityTests
import Langlands.Stabilization.Geometric.UnipotentHeckeUnits

/-! The identity return inputs on a measured Levi interval at an added place. -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

open CoefficientCase OrbitalLevis PlaceProjection

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace CoefficientSystem.Resolved.RawFamilies

attribute [local instance] Original.order

variable (H : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})
    (hf : UnipotentFactorizationStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u}) (ha : A ∈ X.cases)

/-- Only the membership consequences of the two identity bases are used
in constructing the pairs. The additional scales are all one. -/
def identityPairs (O : H.Original hl A) (Y : O.L.L.Level S)
    (full : X.IdentityBasis Y.full) (sub : ∀ i, X.IdentityBasis (Y.sub i)) :
    ∀ M, UnipotentSeries.Pair (Y.atLevi M) :=
  WithTop.recTopCoe (H.pair hl hf hr ha full.member (fun _ => 1))
    (fun i => H.pair hl hf hr (O.L.member i) (sub i).member (fun _ => 1))

/-- On the full group and each Levi the test at the new places is the
central-character unit. No projection of general elliptic products is required. -/
structure IdentityInterval (O : H.Original hl A) (S : Finset (Place F)) where
  Y : O.L.L.Level S
  full : X.IdentityBasis Y.full
  sub : ∀ i, X.IdentityBasis (Y.sub i)
  s : ∀ i, (Y.sub i).I.Stable → ℂ
  integrals : IntervalIntegrals Y (H.identityPairs hl hf hr ha O Y full sub)
  ambient : Y.unit.val = IntegralUnit.value A.ζ (S \ A.V)
  levi : ∀ i, (integrals.t i).val = IntegralUnit.value (O.L.L.levi i).M.ζ (S \ (O.L.L.levi i).M.V)
  sections : integrals.Sections O.L.W
  splitting : integrals.BasisSplitting

namespace IdentityInterval

variable {H hl hf hr ha} {O : H.Original hl A} (D : H.IdentityInterval hl hf hr ha O S)
    (hi : UnipotentInductionStatement.{u,v,w,r}) {p : A.ζ.Part A.V}
    (hp : A.ζ.IsUnipotentPart A.V p)

def level : StableLevel A p S :=
  O.L.identityLevel (Y := D.Y) D.full D.sub D.s hi hp

theorem spherical (he : H.IntegralAt ha S) :
    SphericalUnit A.Z (S \ A.V) (H.K ha) D.Y.unit.val := by
  rw [D.ambient]
  exact IntegralUnit.spherical A.T.arch (fun v => (Finset.mem_sdiff.mp v.property).2)
    (H.source ha).unramified he

theorem laws (R : X.HeckeRealization) (hc : ConjugacyMeasureStatement.{u})
    (hu : ∀ i, (O.L.L.levi i).M.G.FiniteLocalUnipotent)
    (he : ∀ i, H.IntegralAt (O.L.member i) S) : D.integrals.Laws O.L.W := by
  refine D.sections.laws R hc O.L.member (fun i => (D.sub i).member) hu ?_ D.splitting
  intro i
  rw [D.levi]
  change SphericalUnit _ _ (H.series hl (O.L.member i)).K _
  rw [(H.selected hl (O.L.member i)).1]
  exact IntegralUnit.spherical (O.L.L.levi i).M.T.arch
    (fun v => (Finset.mem_sdiff.mp v.property).2) (H.source (O.L.member i)).unramified (he i)

/-- Convert the two expansions and strict splitting to the ordinary tests
for the selected level. Each projection uses the raw source of its own case. -/
theorem inputs (R : X.HeckeRealization) (ht : TransferRowsStatement.{u})
    (hc : ConjugacyMeasureStatement.{u})
    (hu : ∀ i, (O.L.L.levi i).M.G.FiniteLocalUnipotent)
    (he : ∀ i, H.IntegralAt (O.L.member i) S) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (hb : UnipotentBoundedStatement.{u}) (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hlb : UnipotentLabelEquivalenceStatement.{u}) (hcl : UnipotentClassStatement.{u})
    (hz : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hj : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (hint : UnipotentInterpolationStatement.{u,u,u})
    (hcoord : UnipotentMeasureCoordinatesStatement.{u,v,w,r,u}) :
    (D.level hi hp).IdentityInputs := by
  let E := D.integrals.ordinary (D.laws R hc hu he) hb hm O.L.support O.radical
  refine O.L.identityInputs (Y := D.Y) D.full D.sub D.s hi hp R ha ht q hq
    ⟨O.L.integralTests D.full D.sub D.s hi hp ha E ?_ ?_ hlb hcl hz hj hint hcoord⟩
  · exact (H.selected hl ha).2.2.2
  · exact WithTop.recTopCoe (H.selected hl D.full.member).2.2.2
      (fun i => (H.selected hl (D.sub i).member).2.2.2)

end IdentityInterval
end CoefficientSystem.Resolved.RawFamilies
end Langlands.Stabilization.Geometric
