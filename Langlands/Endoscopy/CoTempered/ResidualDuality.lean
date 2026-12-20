import Langlands.Endoscopy.CoTempered.TraceGamma
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.CoTempered.StandardParameter
import Langlands.Endoscopy.Parameter.WeilConstituents
import Mathlib.RepresentationTheory.Semisimple

/-! # The two residual self-dualities in the standard-module diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure

universe u g r i o t v k

/-- The inducing packet and the standard parameter supply the two dualities
needed to compare the mixed gamma factors. The tempered part `τ₀` belongs
to the standard module of the inducing representation. -/
def ResidualDualityStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p),
    (matrixObject D.factors.ψ₀.val).representation.IsSemisimpleRepresentation →
    (matrixObject D.factors.φπ₀.val).representation.IsSemisimpleRepresentation →
    ∀ (τ₀ : Key K) (e : StarCoordinates D.factors τ₀.G T.base)
      {a : ℕ} (φτ₀ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) a),
      (∃ ψ, aClassOf ψ = τ₀.ψ.val ∧ ∀ w d z,
        Matrix.trace (ψ.val ((w,d),z)).val = Matrix.trace (φτ₀.val (e.move w,d)).val) →
    ∀ m : Multiset (Piece D.factors.F D.factors.E),
      Realizes D.factors.φπ₀ (⟨a, φτ₀⟩ ::ₘ paired D.factors.lift m) →
      D.factors.ResidualDual

end Langlands.Endoscopy.CoTempered.MainDiagram
