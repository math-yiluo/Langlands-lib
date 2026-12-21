import Langlands.Endoscopy.CoTempered.MiddleParameters
import Langlands.Endoscopy.CoTempered.GoodPartKeys
import Langlands.Endoscopy.CoTempered.GoodPartValues
import Langlands.Endoscopy.CoTempered.BlockParameter
import Langlands.Endoscopy.Classification.LocalBlockTwist

/-! # Block characters for all ranks in a family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates Parameter
open Langlands.LocalFactor CommonClosure Langlands.Weil.Local

universe u t v k i g r o

/-- All Weil coordinates come from one identification of the ground group.
This includes indices at which a parameter has yet to be constructed. -/
def CommonGround {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {c : Option (QuadraticWeilLift F E)}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {C : BlockParameters B c}
    (M : B.BlockModels C.rep) (base : V ≃ₜ* localWeilGroup F) : Prop :=
  ∀ (G : Index (Quadratic V)) (e : G.extension = K) w, (M.weil G e w).val = base (ground G w)

/-- Recover the character and duality conditions used in constructing intermediate
parameters, using the same representatives as in the one-block calculation. -/
def ChartCatalogStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {c : Option (QuadraticWeilLift F E)}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (_A : PacketCoordinates B)
    (C : BlockParameters B c) (M : B.BlockModels C.rep) (base : V ≃ₜ* localWeilGroup F),
    (K = none ↔ c = none) → CommonGround M base →
    (∀ x y : Key K, RankChange x.G y.G → ∀ b,
      B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P y).group b) →
    BlockTraceCatalog B ∧ CatalogConditions B

end Langlands.Endoscopy.CoTempered
