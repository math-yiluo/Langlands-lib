import Langlands.Endoscopy.CoTempered.StarCentralField
import Langlands.Endoscopy.Classification.LocalSystem

/-! # Central induction from a tempered presentation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
universe u g r i o t v k l a

/-- The packet inputs supply the central splitting when the single-segment
induction is identified with a presentation at a tempered key in range. -/
def StarCentralPresentationStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G →
    ∀ {K : Option (Quadratic V)} {P : StarPlace.{u,t} V} (M : StarFieldModels P (L.table K))
      {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (ρ : Λ) (x : Key K) (b : (L.table K).C.Block)
      (z : Key K) (q : (L.table K).Presentation z) (j : Fin q.t)
      (d : ((L.table K).packet q.residual).Occ),
      (z.G = G ∨ z.G.degree < G.degree) → x.G.SameFamily z.G → z.G.Tempered z.ψ →
      M.sign ((L.table K).P x).group = M.sign ((L.table K).P z).group →
      (∀ w t a, Matrix.trace ((M.rep (q.gl j)).val ((w,t),a)).val =
        Matrix.trace ((M.first b).val (w,t)).val) →
      (∀ H, S.Induced H ((L.table K).group q.residual) {HalfSegment.central ρ 1} →
        H = (L.table K).group z) →
      (∀ I : S.Induced ((L.table K).group z) ((L.table K).group q.residual)
          {HalfSegment.central ρ 1},
        Nonempty (((L.ops K).ind q (((L.table K).packet q.residual).toSupport d)).Equiv
          (I.ind (((L.table K).packet q.residual).label d)))) →
      Nonempty (StarCentralModel M S ρ x b q.residual d)

end Langlands.Endoscopy.CoTempered
