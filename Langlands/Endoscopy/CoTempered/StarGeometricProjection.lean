import Langlands.Endoscopy.CoTempered.StarTableCommutation
import Langlands.Endoscopy.CoTempered.StarTableQuotient

/-! # Projection of the cuspidal geometric series to one general linear factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear StarTableQuotient
universe t v k i g r o w u

namespace StarGeometricProjection

/-- A composition series whose factors, with repetitions and up to permutation,
are the indicated family. The equivalence indexes the grades by the family. -/
def ListsFactors {G : Type*} [Group G] {ι : Type*} (X : Rep.{r} ℂ G) (Y : ι → Rep.{r} ℂ G) : Prop :=
  ∃ (n : ℕ) (s : ObjectRepFiltration X n), s.HasSimpleFactors ∧
    ∃ e : ι ≃ Fin n, ∀ j, Nonempty ((s.gradedRepresentation (e j)).ρ.Equiv (Y j).ρ)

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
    {H H' M : B.C.G} {m : ℕ}

/-- The lower Jacquet factors and the induction factors arising from each of them.
When there is no lower parabolic the middle family is empty. -/
def Lower (τ : B.S.Irr H')
    (Z : Fin m → SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E))
    (q : Fin m → B.S.Irr M) (b : Fin m → ℕ) (a : ∀ j, Fin (b j) → B.S.Irr H') : Prop :=
  (m = 0 ∧ ∀ N, D.levi H' (D.rank ρ) N = none) ∨
  ∃ P, D.levi H' (D.rank ρ) M = some P ∧
    ListsFactors (jacquet P ((B.Y.group H').model τ)).obj
      (fun j => Rep.of (tensor P (Z j) ((B.Y.group M).model (q j)))) ∧
    ∀ j, ListsFactors (P.induced (D.seg ρ d) (q j)).obj
      (fun k => ((B.Y.group H').model (a j k)).obj)

/-- The two end terms and all middle terms at the specified Levi rank. The
reflected term is allowed to have a different residual label. -/
def terms (L : TableLevi B E H H' (D.rank ρ))
    (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)) (τ θ : B.S.Irr H')
    (Z : Fin m → SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E))
    (b : Fin m → ℕ) (a : ∀ j, Fin (b j) → B.S.Irr H') :
    Option (Option (Σ j, Fin (b j))) → Rep.{max g r} ℂ L.M
  | none => Rep.of (tensor L (D.seg ρ d) ((B.Y.group H').model τ))
  | some none => Rep.of (tensor L R ((B.Y.group H').model θ))
  | some (some x) => Rep.of (tensor L (Z x.1) ((B.Y.group H').model (a x.1 x.2)))

end StarGeometricProjection
open StarGeometricProjection

/-- An unprojected description by composition series at the inducing rank,
with the radical and admissibility assumptions for the selected upper Levi. -/
def TableJacquetData.GeometricSeries {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {W : Type w}
    (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
    (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)) : Prop :=
  ∀ (H' : B.C.G) (τ : B.S.Irr H'), ∃ H L, D.levi H (D.rank ρ) H' = some L ∧
    Jacquet.Localization.IsLimitOfCompactSubgroups L.U ∧
    (L.induced (D.seg ρ d) τ).IsAdmissible ∧
    ∃ (M : B.C.G) (m : ℕ) (Z : Fin m → SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E))
      (q : Fin m → B.S.Irr M) (b : Fin m → ℕ) (a : ∀ j, Fin (b j) → B.S.Irr H')
      (θ : B.S.Irr H'), (∀ j, (Z j).IsIrreducible) ∧ Lower D ρ d τ Z q b a ∧
      ListsFactors (jacquet L (L.induced (D.seg ρ d) τ)).obj (terms D ρ d L R τ θ Z b a)

/-- Project the series at the inducing rank when the reflected term has an
inequivalent general linear factor. -/
def StarGeometricProjectionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
    (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)),
    D.Tower → (D.seg ρ d).IsIrreducible → R.IsIrreducible →
    ¬ Nonempty (R.representation.Equiv (D.seg ρ d).representation) →
    D.GeometricSeries ρ d R → D.ProjectedCount ρ d

end Langlands.Endoscopy.CoTempered
