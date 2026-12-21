import Langlands.Endoscopy.CoTempered.StarApplication
import Langlands.Endoscopy.CoTempered.StarTensor

/-! # Common field coordinates for the scalar induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
universe u g r i o t v k

/-- The field, conjugation and identification of the ground Weil group that
remain fixed when changing the packet or its distinguished factor. -/
structure StarPlace (V : Type t) [Group V] [TopologicalSpace V] where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{u} p
  E : Extension F
  lift : Option (QuadraticWeilLift F E)
  base : V ≃ₜ* localWeilGroup F

attribute [instance] StarPlace.prime
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- Forget the parameters, additive character and measure. -/
def StarFactors.place (X : StarFactors.{u}) (base : V ≃ₜ* localWeilGroup X.F) :
    StarPlace.{u,t} V := ⟨X.p, X.F, X.E, X.lift, base⟩

abbrev StarPlace.Label (P : StarPlace.{u,t} V) :=
  IrreducibleBasis.{u,0} (weilSubgroup P.F P.E)

/-- Tensor representatives for the individual catalog entries, with the
same Weil coordinates at every group index. The type of a block is read
from its Arthur pairing, before imposing co-temperedness. -/
structure StarFieldModels (P : StarPlace.{u,t} V) (B : PacketTable.{t,v,k,i,g,r,o} K) where
  rep : ∀ b, ARep nonarchimedean (weilSubgroup P.F P.E) (B.C.dim b)
  models : B.BlockModels rep
  agrees : ∀ (x : Key K) w, (models.weil x.G x.field_eq w).val = P.base (ground x.G w)
  first : ∀ b, LRep nonarchimedean (weilSubgroup P.F P.E) (B.C.lDim b)
  tensor : ∀ b, GlobalGL.TensorFormula ⟨_, B.C.lPos b⟩ ⟨_, B.C.arthurPos b⟩
    (first b) (rep b).val
  simple : ∀ b, (matrixObject (first b).val).IsIrreducible
  sign : B.C.G → ℂ
  good : ∀ y b, B.C.goodType y b ↔
    HasParity (((weilAction P.lift).prodTrivial SL₂).prodTrivial SL₂) (rep b).val (sign y)

/-- For the co-tempered rows, the fixed field models supply exactly the
Weil labels and length tests of the scalar induction. -/
def StarFieldStatement : Prop :=
  CompleteReducibilityStatement.{u} → StarTensorStatement.{u,g,r,i,o,t,v,k} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B), GroundCompatible M.models ∧
    ∀ {x : Key K} {p : B.Presentation x} {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p),
      D.factors.place T.base = P →
      (∀ b, B.C.goodType (B.P p.residual).group b ↔ B.C.goodType (B.P x).group b) →
      B.Presents x → B.Presents p.residual → x.G.CoTempered x.ψ →
      (B.P p.residual).bad = 0 → StarWeilCoordinates T P.Label

end Langlands.Endoscopy.CoTempered
