import Langlands.Endoscopy.Weighted.RootFamilyGeometry

/-! # Both centralizer operations for the complete elliptic families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u
variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : EllipticRootBase D K B Γ E}

namespace EllipticRootFamily
variable (F : EllipticRootFamily S) (g : F.Geometry)

/-- The diagram at the full ambient lift in the coordinates of the centre geometry. -/
def ambient (q : S.Lift) : AmbientRootDiagram (F.geometry g) where
  A := (S.diagram q).A
  F := (S.diagram q).F
  T := (S.diagram q).T
  table := (S.diagram q).table
  quotient := S.quotient q
  projection := S.projection q
  twist := S.twist q
  subsystem := by
    obtain ⟨z, hz⟩ := q.property
    rw [S.centralizer q z hz]
    exact fun _ hy => hy.1

/-- The coroots of the ordinary induced centralizer at the projected class. -/
def ProjectedRoots (q : S.Lift) (L : S.Bar) : Prop :=
  let H := (F.bar L).P.Gs ((F.proj L).project q)
  H.placement.characters '' ((F.ambient g q).second ((F.ambient g q).kept L)) =
    Set.range H.datum.datum.coroot

end EllipticRootFamily

/-- Root realization of the nonstandard maps and the Levi spaces, retaining
all the original diagrams on the covers. -/
def RootFamilyCentralizersStatement (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (S : EllipticRootBase D K B Γ E) (F : EllipticRootFamily S) (g : F.Geometry),
    (∀ q L, F.ProjectedRoots g q L) ∧
    (∀ q L, (S.diagram q).table.matchRoot '' (S.forward q L).roots = (F.ambient g q).kept L) ∧
    (∃ N : NonstandardCentralizers (F.geometry g), N.r = S.r ∧ N.diagram = F.ambient g ∧
      (∀ L, N.barRoots L = B.datum.coroot '' L.roots) ∧
      (∀ q l, (N.diagram q).first (N.roots q l) = S.first q '' l.roots)) ∧
    ∃ U : LeviCentralizerSpaces F.diagram S.a,
      ∀ q, U.roots q = (S.diagram q).T.e₂ '' Set.range (S.diagram q).F.datum.coroot

end Langlands.Endoscopy.Weighted
