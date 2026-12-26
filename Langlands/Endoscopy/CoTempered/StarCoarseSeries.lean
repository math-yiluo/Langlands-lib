import Langlands.Endoscopy.CoTempered.StarMiddleSeries

/-! # A coarse geometric filtration at the inducing rank -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection
universe t v k i g r o w u

namespace StarGeometricProjection
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' M : B.C.G} {n : ℕ}

/-- The grade is the image of the lower Jacquet module by a functor exact
on smooth representations. Only its effect on occurring factors is needed. -/
def MiddleImage (L : TableLevi B E H H' n) (P : TableLevi B E H' M n)
    (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (τ : B.S.Irr H')
    (C : Rep.{max g r} ℂ L.M) : Prop :=
  let J := jacquet P ((B.Y.group H').model τ)
  J.HasFiniteLength ∧ J.IsAdmissible ∧
  ∃ F : SmoothRep.{0,g,max g r} ℂ P.M ⥤ SmoothRep.{0,g,max g r} ℂ L.M,
    F.PreservesZeroMorphisms ∧ Derivative.Mirabolic.MapsShortExactIntertwiners F ∧
    Nonempty ((F.obj J).representation.Equiv C.ρ) ∧
    ∀ (Z : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (q : B.S.Irr M),
      Z.IsAdmissible → Z.IsIrreducible →
      let A := (P.tensorLeft Z).obj ((B.Y.group M).model q)
      SmoothRep.IsSubquotient A J → (P.induced Y q).IsAdmissible ∧
        Nonempty ((F.obj A).representation.Equiv (tensor L Z (P.induced Y q)))

variable {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
    (L : TableLevi B E H H' (D.rank ρ))
    (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)) (τ θ : B.S.Irr H')

/-- The two outer grades, together with the grade from a lower parabolic
when present. Their positions are arbitrary and zero grades may intervene. -/
def Coarse : Prop :=
  ∃ (l : ℕ) (s : ObjectRepFiltration (jacquet L (L.induced (D.seg ρ d) τ)).obj l)
    (i j : Fin l), i ≠ j ∧
    Nonempty ((s.gradedRepresentation i).ρ.Equiv (tensor L (D.seg ρ d) ((B.Y.group H').model τ))) ∧
    Nonempty ((s.gradedRepresentation j).ρ.Equiv (tensor L R ((B.Y.group H').model θ))) ∧
    (((∀ N, D.levi H' (D.rank ρ) N = none) ∧
      ∀ k, k ≠ i → k ≠ j → Subsingleton (s.gradedRepresentation k)) ∨
    ∃ (M : B.C.G) (P : TableLevi B E H' M (D.rank ρ)) (p : Fin l),
      D.levi H' (D.rank ρ) M = some P ∧ p ≠ i ∧ p ≠ j ∧
      MiddleImage L P (D.seg ρ d) τ (s.gradedRepresentation p) ∧
      ∀ k, k ≠ i → k ≠ j → k ≠ p → Subsingleton (s.gradedRepresentation k))

/-- The refinement with the reflected residual label kept fixed. -/
def Refined : Prop :=
  ∃ (M : B.C.G) (m : ℕ) (Z : Fin m → SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E))
    (q : Fin m → B.S.Irr M) (b : Fin m → ℕ) (a : ∀ j, Fin (b j) → B.S.Irr H'),
    (∀ j, (Z j).IsIrreducible) ∧ Lower D ρ d τ Z q b a ∧
    ListsFactors (jacquet L (L.induced (D.seg ρ d) τ)).obj (terms D ρ d L R τ θ Z b a)

end StarGeometricProjection

/-- Refine the coarse geometric filtration using finite length of induction. -/
def StarCoarseSeriesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      {H H' : B.C.G} (L : TableLevi B E H H' (D.rank ρ))
      (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)) (τ θ : B.S.Irr H'),
      (D.seg ρ d).IsIrreducible → R.IsIrreducible → D.FiniteInduction ρ d →
      Coarse D ρ d L R τ θ → Refined D ρ d L R τ θ

end Langlands.Endoscopy.CoTempered
