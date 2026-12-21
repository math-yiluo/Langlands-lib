import Langlands.Endoscopy.CoTempered.StarField
import Langlands.Endoscopy.CoTempered.BlockParameter
import Langlands.Endoscopy.CoTempered.StarSelect

/-! # Realizing the inducing parameters over a fixed field -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne NonabelianSystem.DeligneHenniart
universe u g r i o t v k

/-- At a one-factor presentation of a co-tempered key, construct the inducing
parameters with the specified character, measure and residual ordinary parameter.
The first special linear factor of the distinguished block has length one. -/
def StarInducingFieldStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B) (_ : PacketCoordinates B) (C : BlockParameters B P.lift),
    C.rep = M.rep → (K = none ↔ P.lift = none) → (P.lift = none → P.E = baseExtension P.F) →
    ∀ (ψF : AdditiveCharacter P.F (baseExtension P.F)) (μ : HaarMeasure P.F P.E),
      CommonClosureSpectral.IsSelfDual P.F P.E
        (traceCharacter P.F (baseExtension P.F) P.E bot_le ψF) μ →
      ∀ {x : Key K} (p : B.Presentation x), B.Presents x → x.G.CoTempered x.ψ → p.t = 1 →
      ∀ (j : Fin p.t) (φ : LRep nonarchimedean (weilSubgroup P.F P.E) p.residual.G.degree),
      ∃ I : StarInducing.{u,g,r,i,o,t,v,k} p, I.j = j ∧ I.F.place I.base = P ∧ I.F.a = 1 ∧
        HEq I.F.ψF ψF ∧ HEq I.F.μ μ ∧ HEq I.F.φπ₀ φ ∧ HEq I.F.δ (M.first (p.gl j)) ∧
        HEq I.F.gl (M.rep (p.gl j)) ∧ HEq I.F.ρ (wdWeil (artinNorm P.F P.E) (M.first (p.gl j)))

end Langlands.Endoscopy.CoTempered
