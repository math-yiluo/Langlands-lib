import Langlands.Endoscopy.TwistedTransferFactor.FixedDual
import Langlands.Endoscopy.TwistedTransferFactor.PinnedFixed
import Langlands.Endoscopy.TwistedTransferFactor.ImprovedFirst

/-! # The improved splitting term on the canonical fixed torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor LocalDuality FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The splitting term is represented by a lift of the diagonal cocycle to the
kernel of the twist minus the identity, paired with the restriction of `s`. -/
def SplittingFrame.IsFirst {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F (AlgebraicClosure F) G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G}
    {a : splitCharacters F (AlgebraicClosure F) T → (AlgebraicClosure F)ˣ}
    (X : SplittingFrame B θ i a)
    (s : DualPoints ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T))
    (z : SplittingTerm F) : Prop :=
  ∃ (m : Model (AlgebraicClosure F) θ (FixedTorus.inclusion θ))
    (κ : fixedDual (torusAction F (AlgebraicClosure F) (subgroup θ)))
    (c : TorusH1 F (AlgebraicClosure F) (subgroup θ)),
    κ.val = FixedTorus.restrict (AlgebraicClosure F) θ s ∧
    X.IsRefinement (FixedTorus.inclusion θ) c ∧ z = ⟨subgroup θ, m.fixedTorus, κ, c⟩

/-- The first term exists uniquely for a Galois-stable twisted dual class,
is independent of both representatives, and admits an ordinary pairing formula
if the class has a Galois-fixed representative. -/
def CanonicalFirstStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F (AlgebraicClosure F) G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G}
    {a : splitCharacters F (AlgebraicClosure F) T → (AlgebraicClosure F)ˣ},
    IsSimplyConnected G → ∀ X : SplittingFrame B θ i a,
    let bc := CommGroupScheme.baseChange (toAlgebraicClosure F)
    ∀ s : DualPoints (bc.obj T),
    (GaloisModuloTwist (AlgebraicClosure F) θ s ↔ ∃! z, X.IsFirst s z) ∧
    (∀ (Y : SplittingFrame B θ i a) (v : DualPoints (bc.obj T)) (z : SplittingTerm F),
      X.IsFirst s z ↔ Y.IsFirst (s * pullDual (bc.map θ.hom) v / v) z) ∧
    ∀ z, X.IsFirst s z → ∀ κ : fixedDual (torusAction F (AlgebraicClosure F) T),
      FixedTorus.restrict (AlgebraicClosure F) θ κ.val = FixedTorus.restrict (AlgebraicClosure F) θ s →
      ∃ c, IsSplittingInvariant d i a c ∧ HasTorusValue F (AlgebraicClosure F) T κ c z.value

end Langlands.Endoscopy.TwistedTransferFactor
