import Langlands.Endoscopy.TwistedTransferFactor.FrameNorm
import Langlands.Endoscopy.TwistedTransferFactor.SecondVariation

/-! # The two corrected quotients under change of twisted a-data -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor LocalDuality FixedTorus SplittingFrame

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- In particular, changing between two special choices has special ratio. -/
theorem IsSpecial.div {V W : Type*} [AddCommGroup V] [Div W] {R : Finset V}
    {f g : V → W} (hf : IsSpecial R f) (hg : IsSpecial R g) :
    IsSpecial R (fun x => f x / g x) := by
  intro x hx h
  exact congrArg₂ (· / ·) (hf x hx h) (hg x hx h)

/-- For a special ratio of twisted a-data and fixed χ-data, the first and second
terms vary by the same multiplier. Both corrected quotients are unchanged. -/
def ADataCancellationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F (AlgebraicClosure F) G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G}
    {a a' : splitCharacters F (AlgebraicClosure F) T → (AlgebraicClosure F)ˣ},
    IsConnectedReductive G → ∀ (X : SplittingFrame B θ i a) (Y : SplittingFrame B θ i a')
    (s : DualPoints ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T))
    (t : TorusPoints (AlgebraicClosure F) T)
    (z z' : SplittingTerm F), X.IsFirst s z → Y.IsFirst s z' →
    RationalModuloTwist (AlgebraicClosure F) θ t → (X.rootValues t s).Regular →
    let ρ := characterLattice.galoisRepresentation F (AlgebraicClosure F) (subgroup θ)
    let R := X.restrictedSet
    ∀ (A A' : splitCharacters F (AlgebraicClosure F) (subgroup θ) → (AlgebraicClosure F)ˣ),
    X.PullsBack a A → Y.PullsBack a' A' → IsSpecial R (fun x => A' x / A x) →
    ∀ χ, IsChiDatum ρ (indivisible R) χ →
      (∃! P, (X.rootValues t s).IsSecond ρ A χ P) ∧
      (∃! P', (Y.rootValues t s).IsSecond ρ A' χ P') ∧
      ∀ P P', (X.rootValues t s).IsSecond ρ A χ P → (Y.rootValues t s).IsSecond ρ A' χ P' →
        z'.value / z.value = P'.deltaII / P.deltaII ∧
        z'.value / P'.deltaII = z.value / P.deltaII ∧
        P'.deltaII / z'.value = P.deltaII / z.value

end Langlands.Endoscopy.TwistedTransferFactor
