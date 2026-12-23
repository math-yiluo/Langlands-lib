import Langlands.Endoscopy.CoTempered.OrderedProduct
import Langlands.Endoscopy.CoTempered.OrderedChart

/-! # Rational residual integrals in full Levi matching -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers HarmonicAnalysis
open SimultaneousTransfer LocalGroup.OrderedOrbits OrderedResidual LeviIndex
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u v k i g r o a d b

namespace OrderedProduct
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K} {D : B.Transfers.{u,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {U : R.linear.Twists p} {w : p.Weyl} {s : A (B.P p.residual).I}
    (T : LeviCycles.Blocks.{u,v,k,i,g,max g r,o,d,g} U w)
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}

/-- Identify the orbital integrands of every residual slice with rational
ones. Both sides are read in the cycle coordinates of the GL variables. -/
def Slices {Y : D.OrderedCuts p.residual s} (C : ProductChart Y m)
    (e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p)
    (φ : SchwartzBruhat (R.linear.Levi p))
    (h : SchwartzBruhat (T.H.X × LeviCycles.Pair D p.residual s))
    (u : (∀ j, (T.X j).X) → X.tests.Test) (v : (∀ j, (T.Y j).X) → V.tests.Test) : Prop :=
  (∀ z, C.classes.SourceTest (SchwartzBruhat.sliceSnd φ (e z)) (u z)) ∧
  (∀ z, C.classes.TargetTest (toKeys D p.residual s (SchwartzBruhat.sliceSnd h (T.β.symm z))) (v z))

/-- The two raw residual sums as actual GL test functions. -/
def RawTests (m : LocalMatching X V) (δ : m.N.rows V.E)
    (u : (∀ j, (T.X j).X) → X.tests.Test) (v : (∀ j, (T.Y j).X) → V.tests.Test)
    (f : SchwartzBruhat (∀ j, (T.X j).X)) (g : SchwartzBruhat (∀ j, (T.Y j).X)) : Prop :=
  (∀ z, f z = Transfer.transferSum X.D (Transfer.rawFactor m.A) δ.val (m.reps δ) (u z)) ∧
  (∀ z, g z = Transfer.stableOrbitalIntegral V.S δ.val (V.S.representatives δ.val) (v z))

end OrderedProduct

open OrderedProduct

set_option maxHeartbeats 3200000 in
/-- Obtain rational slices even for unrestricted source tests. For any such
choices the unshifted matches are characterized by the product of the cycle
orbital sums with the raw residual sums. -/
def OrderedRationalStatement : Prop :=
  OrderedOrbitalStatement.{g,b} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K} {D : B.Transfers.{u,v,k,i,g,max g r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}
    {U : R.linear.Twists p} {w : p.Weyl} {s : A (B.P p.residual).I}
    (T : LeviCycles.Blocks.{u,v,k,i,g,max g r,o,d,g} U w)
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}
    {Y : D.OrderedCuts p.residual s} (C : ProductChart Y m)
    (e : (∀ j, (T.X j).X) ≃ₜ R.linear.tuples p)
    (φ : SchwartzBruhat (R.linear.Levi p))
    (h : SchwartzBruhat (T.H.X × LeviCycles.Pair D p.residual s)),
    Supported D p.residual s T.H h →
    (∃ u v, Slices (R := R) T C e φ h u v) ∧
    ∀ u v, Slices (R := R) T C e φ h u v →
      (∀ δ, ∃ f g, RawTests T m δ u v f g) ∧
      (Matches (R := R) T Y e φ h ↔ ∀ δ f g, RawTests T m δ u v f g →
        ∀ γ, ratio D p.residual s * T.O.productSum γ f = T.E.productSum γ g)

end Langlands.Endoscopy.CoTempered
