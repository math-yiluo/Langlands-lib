import Langlands.Endoscopy.CoTempered.StarSupportMiddle
import Langlands.Endoscopy.CoTempered.StarSupportOutside

/-! # From parabolic intersections to the inducing-rank support grades -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection
universe t v k i g r o w u

/-- Positions of the identity, reflection and possible exchange orbit.
Every remaining representative meets a proper general linear block radical. -/
def TableJacquetData.SupportPositions {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w}
    (D : TableJacquetData B E W) (ρ : W) {H H' : B.C.G} (L : TableLevi B E H H' (D.rank ρ))
    (a : GeneralLinear (D.rank ρ) E ≃ₜ* GeneralLinear (D.rank ρ) E)
    (b : (B.Y.group H').X ≃ₜ* (B.Y.group H').X) : Prop :=
  ∃ (m : ℕ) (s : Geometric.OrderedDoubleCosets L.P L.P m) (i j : Fin m) (c : L.M ≃ₜ* L.M),
    let cut := fun k => L.ProjectsAt (s.representative k) ∧ L.CutsBlock (s.representative k)
    i ≠ j ∧ s.representative i = 1 ∧ L.Outside (s.representative j) c ∧
    (∀ x, L.equiv (c x) = (a (L.equiv x).1,b (L.equiv x).2)) ∧
    (((∀ N, D.levi H' (D.rank ρ) N = none) ∧ ∀ k, k ≠ i → k ≠ j → cut k) ∨
      ∃ (M : B.C.G) (P : TableLevi B E H' M (D.rank ρ)) (p : Fin m),
        D.levi H' (D.rank ρ) M = some P ∧ p ≠ i ∧ p ≠ j ∧
        Nonempty (L.Middle P (s.representative p)) ∧
        ∀ k, k ≠ i → k ≠ j → k ≠ p → cut k)

/-- The support filtration has the desired inducing-rank grades, with the
specified residual representation on the reflected orbit. -/
def StarSupportGradesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
    {H H' : B.C.G} [SigmaCompactSpace (B.Y.group H).X]
    [IsTopologicalGroup (GeneralLinear (D.rank ρ) E)] (L : TableLevi B E H H' (D.rank ρ))
    (a : GeneralLinear (D.rank ρ) E ≃ₜ* GeneralLinear (D.rank ρ) E)
    (b : (B.Y.group H').X ≃ₜ* (B.Y.group H').X)
    (R : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ) E)) (τ θ : B.S.Irr H'),
    L.InductionTopology → Jacquet.Localization.IsLimitOfCompactSubgroups L.U →
    GeneralLinear.IsSupercuspidal (D.seg ρ d).representation → D.SupportPositions ρ L a b →
    Nonempty (Representation.Equiv ((D.seg ρ d).representation.comp a.toMonoidHom) R.representation) →
    Nonempty (Representation.Equiv (((B.Y.group H').model τ).representation.comp b.toMonoidHom)
      ((B.Y.group H').model θ).representation) →
    InducedGrades.{t,v,k,i,g,r,o,w,u} D ρ d L R τ θ

end Langlands.Endoscopy.CoTempered
