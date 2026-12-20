import Langlands.Endoscopy.CoTempered.InitialTensor
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.Parameter.DirectSumL

/-! # The associated parameter of the good-parity inducing representation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k

/-- Read the entire multiset of twists in the associated parameter from the
trace presentations of the packet and its blocks. -/
def StarShapeStatement : Prop :=
  DirectSumLStatement.{u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (U : StarCaseRealization X T), B.Presents p.residual →
    ∀ (ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) (X.dim b)),
    (∀ b (d : SL₂), (ρ b).val (1,d) = 1) →
    (∀ j w, Matrix.trace ((ρ (U.label j)).val (w,1)).val =
      Matrix.trace ((U.block j).φ.val (w,1)).val) →
    InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep X.D.factors.ψ₀)
      ρ (initialStrings X.φ₀)

end Langlands.Endoscopy.CoTempered
