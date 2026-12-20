import Langlands.Endoscopy.Weighted.RootFamilyCentralizers
import Langlands.Endoscopy.Weighted.EllipticDescent
import Langlands.Endoscopy.Weighted.DiagramActions

/-! # The selected pair of covers in the initial Levi coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u
variable {D K B A Z H H' : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : EllipticRootBase D K B Γ E} {F : EllipticRootFamily S}

/-- Express the quotient torus and the first cover in new lattice coordinates. -/
def DiagramTorusMaps.relabel (T : DiagramTorusMaps D H B A Z) (e : H.Y ≃+ H'.Y) :
    DiagramTorusMaps D H' B A Z where
  θ := T.θ
  n := T.n
  π := e.toAddMonoidHom.comp T.π
  quotient := ⟨T.quotient.positive, T.quotient.period, e.surjective.comp T.quotient.onto,
    fun x => by simpa using T.quotient.kernel x⟩
  f := T.f
  fixed := T.fixed
  e₁ := e.toAddMonoidHom.comp T.e₁
  e₂ := T.e₂
  inj_f := T.inj_f
  inj₁ := e.injective.comp T.inj₁
  inj₂ := T.inj₂

def DiagramRootTable.relabel {T : DiagramTorusMaps D H B A Z}
    (P : DiagramRootTable T) (e : H.Y ≃+ H'.Y) : DiagramRootTable (T.relabel (H' := H') e) where
  matchRoot := P.matchRoot
  based := P.based
  ambient := P.ambient
  row := P.row
  d := P.d
  positive := P.positive
  divides := P.divides
  even := P.even
  firstCoroot i := by
    change e (T.e₁ _) = _ • e (T.π _)
    rw [P.firstCoroot, map_nsmul]
  secondCoroot := P.secondCoroot
  firstRoot i x y h := P.firstRoot i x y (e.injective h)
  secondRoot := P.secondRoot

namespace EllipticRootFamily
variable (F) (x : F.diagram.Common)

abbrev left := F.eps x.val.1 (S.forward x.val.1 x.val.2)
abbrev right := (F.bar x.val.2).P.Gs ((F.proj x.val.2).project x.val.1)
abbrev rightBase := (F.bar x.val.2).P.M'

/-- The actual covers of the selected groups before the first torus is relabelled. -/
structure Covers (A Z : BasedDatum.{0,0,0}) where
  T : DiagramTorusMaps D (F.left x).G.datum B A Z
  table : DiagramRootTable T
  C : DiagramAmbient table (F.right x).datum K
  quotient : T.π = (F.left x).G.placement.characters
  projection : T.f = S.i.comp S.j
  twist : T.θ = S.P.θ.val
  barred : ∀ y, C.h ((F.right x).placement.characters y) = y
  coroot₁ : ∀ i, T.e₁ (A.datum.coroot i) = (F.left x).G.datum.datum.coroot (C.firstIndex i)
  coroot₂ : ∀ i, C.h.symm (T.e₂ (Z.datum.coroot i)) =
    (F.right x).datum.datum.coroot (C.secondIndex i)
  semisimple₁ : DiagramSemisimple A
  semisimple₂ : DiagramSemisimple Z
  first : Γ →* A.datum.Aut
  second : Γ →* Z.datum.Aut
  ambientAction : Γ →* K.datum.Aut
  based₁ : ∀ γ, (first γ).indexEquiv '' A.simple = A.simple
  based₂ : ∀ γ, (second γ).indexEquiv '' Z.simple = Z.simple
  transport : ∀ γ, Nonempty (DiagramTransport C (first γ) (second γ)
    ((F.left x).G.action γ).val ((F.right x).action γ).val (ambientAction γ))
  star₁ : ∀ γ y, T.e₁ ((first γ).coweightEquiv.symm y) =
    ((F.left x).G.action γ).val.coweightEquiv.symm (T.e₁ y)
  star₂ : ∀ γ y, C.h.symm (T.e₂ ((second γ).coweightEquiv.symm y)) =
    ((F.right x).action γ).val.coweightEquiv.symm (C.h.symm (T.e₂ y))

namespace Covers
variable {F x} (P : F.Covers x A Z)

abbrev u := (F.left x).chart.u
abbrev v := P.C.h.toAddEquiv
abbrev v₀ := ((F.bar x.val.2).induced ((F.proj x.val.2).project x.val.1)).u.symm.trans P.v
abbrev maps := P.T.relabel (H' := S.Mε.datum) (F.left x).chart.u
abbrev roots := P.table.relabel (H' := S.Mε.datum) (F.left x).chart.u

/-- Choose a first chamber adapted to the Levi and identify each base Levi
as a centralizer of its connected fixed centre. -/
structure BaseLevis : Prop where
  first : Set.range S.Mε.datum.datum.coroot =
    {y ∈ (F.left x).chart.u '' Set.range (F.left x).G.datum.datum.coroot |
      ∀ t ∈ dualNeutral S.Mε.datum (LocalDuality.pinnedFixedCentre S.Mε.datum S.Mε.action),
        t (.ofAdd y) = 1}
  second : P.v₀ '' Set.range (F.rightBase x).datum.datum.coroot =
    {y ∈ P.v '' Set.range (F.right x).datum.datum.coroot |
      ∀ t ∈ dualNeutral B (F.bar x.val.2).Y.fixedM, t (.ofAdd y) = 1}
  levi : IsLevi A P.first {i | P.maps.e₁ (A.datum.coroot i) ∈ Set.range S.Mε.datum.datum.coroot}
  chamber : LeviCorootFace A {i | P.maps.e₁ (A.datum.coroot i) ∈ Set.range S.Mε.datum.datum.coroot}
  action : ∀ γ y, S.Mε.placement.characters (P.T.f
    (P.v₀ (((F.rightBase x).action γ).val.coweightEquiv.symm y))) =
    (S.Mε.action γ).val.coweightEquiv.symm (S.Mε.placement.characters (P.T.f (P.v₀ y)))

variable (g : F.Geometry) (N : NonstandardCentralizers (F.geometry g))

/-- The consequences of the cover and base Levi identifications in the
coordinates used for the descent calculation. -/
structure Ready : Prop where
  quotient : P.maps.π = S.Mε.placement.characters
  actions : DiagramBasedActions P.roots P.first P.second
  levi : IsLevi A P.first (P.maps.firstLevi (F.diagram.aR.map N.r))
  chamber : LeviCorootFace A (P.maps.firstLevi (F.diagram.aR.map N.r))
  barredLevi : ∀ y, P.v₀ ((F.rightBase x).placement.characters y) = y
  actionL : ∀ γ y, (F.left x).chart.u (((F.left x).G.action γ).val.coweightEquiv.symm y) =
    (S.Mε.action γ).val.coweightEquiv.symm ((F.left x).chart.u y)
  actionH : ∀ γ y, P.maps.π (P.maps.f (P.v (((F.right x).action γ).val.coweightEquiv.symm y))) =
    (S.Mε.action γ).val.coweightEquiv.symm (P.maps.π (P.maps.f (P.v y)))
  action₁ : ∀ γ y, P.maps.e₁ ((P.first γ).coweightEquiv.symm y) =
    (S.Mε.action γ).val.coweightEquiv.symm (P.maps.e₁ y)
  action₂ : ∀ γ y, P.maps.e₂ ((P.second γ).coweightEquiv.symm y) =
    P.v (((F.right x).action γ).val.coweightEquiv.symm (P.v.symm (P.maps.e₂ y)))
  levi₁ : P.maps.e₁ '' (A.datum.coroot '' P.maps.firstLevi (F.diagram.aR.map N.r)) =
    Set.range S.Mε.datum.datum.coroot
  levi₂ : P.maps.e₂ '' (Z.datum.coroot '' P.maps.secondLevi (F.diagram.aR.map N.r)) =
    P.v₀ '' Set.range (F.rightBase x).datum.datum.coroot
  cover₁ : (F.left x).chart.u '' Set.range (F.left x).G.datum.datum.coroot =
    P.maps.e₁ '' Set.range A.datum.coroot
  cover₂ : P.v '' Set.range (F.right x).datum.datum.coroot = P.maps.e₂ '' Set.range Z.datum.coroot

/-- Keep the original covers, actions and chamber when selecting the diagram. -/
def selected (h : P.Ready g N) : SelectedLeviDiagram N x where
  A := A
  F := Z
  T := P.maps
  quotient := h.quotient
  projection := P.projection
  twist := P.twist
  data := ⟨P.roots, P.semisimple₁, P.semisimple₂, P.first, P.second,
    h.actions, h.levi, h.chamber⟩
  u := (F.left x).chart.u
  v := P.v
  v₀ := P.v₀
  common y := congrArg (F.left x).chart.u (DFunLike.congr_fun P.quotient.symm y)
  barred := P.barred
  barredLevi := h.barredLevi
  actionL := h.actionL
  actionH := h.actionH
  action₁ := h.action₁
  action₂ := h.action₂
  levi₁ := h.levi₁
  levi₂ := h.levi₂
  cover₁ := h.cover₁
  cover₂ := h.cover₂

end Covers
end EllipticRootFamily

/-- At every common index, the initial Levi coordinates give the selected
diagram and its isogeny agrees with the one in the original coordinates. -/
def RootFamilySelectionStatement (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (S : EllipticRootBase D K B Γ E) (F : EllipticRootFamily S) (g : F.Geometry)
    (N : NonstandardCentralizers (F.geometry g)), N.r = S.r →
    ∀ (x : F.diagram.Common) (A Z : BasedDatum.{0,0,0}) (P : F.Covers x A Z), P.BaseLevis →
    ∃ h : P.Ready g N, ∀ W : DiagramLeviTransfer (P.selected g N h).data,
      IsDiagramIsogeny P.table W.ψ ∧ W.ρ.first = P.first ∧ W.ρ.second = P.second

end Langlands.Endoscopy.Weighted
