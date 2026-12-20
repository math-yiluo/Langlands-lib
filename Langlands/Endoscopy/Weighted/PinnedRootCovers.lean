import Langlands.Endoscopy.Weighted.PinnedRootFamily
import Langlands.Endoscopy.Weighted.RootFamilySelection

/-! # The two pinned covers at a common parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Nonstandard

universe u
variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
  {D K B : BasedDatum.{0,0,0}}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : EllipticRootBase D K B Γ E} {F : EllipticRootFamily S} {π : UnramifiedQuotient k Γ}

/-- Forget only the proof of stability of the base. -/
def StarAction.onDatum {A : BasedDatum.{0,0,0}} (ρ : StarAction Γ A) : Γ →* A.datum.Aut :=
  (basedAutomorphisms A.datum A.base).subtype.comp ρ

namespace EllipticRootFamily.Pinnings
variable (p : F.Pinnings π) (x : F.diagram.Common)

abbrev left : (F.left x).G.Pinning π := p.epsilon x.val.1 (S.forward x.val.1 x.val.2)

abbrev right : (F.right x).onTorusData.Pinning π :=
  (p.barred x.val.2).Gs ((F.proj x.val.2).project x.val.1)

/-- Cover maps and the common root table of the selected pair, using the
star actions of the groups on the two sides of the comparison. -/
structure CoverAt where
  A : BasedDatum.{0,0,0}
  Z : BasedDatum.{0,0,0}
  T : DiagramTorusMaps D (F.left x).G.datum B A Z
  table : DiagramRootTable T
  C : DiagramAmbient table (F.right x).datum K
  quotient : T.π = (F.left x).G.placement.characters
  twist : T.θ = S.P.θ.val
  ambient : C.g = S.i.toIntLinearMap
  sc : C.e = S.j.toIntLinearMap
  barred : ∀ y, C.h ((F.right x).placement.characters y) = y
  first : StarAction Γ A
  second : StarAction Γ Z
  a : UnramifiedPinning π A first
  b : UnramifiedPinning π Z second
  firstMap : a.pinned.group ⟶ (p.left x).pinned.group
  secondMap : b.pinned.group ⟶ (p.right x).pinned.group
  firstCover : a.IsCover (p.left x) firstMap T.e₁.toIntLinearMap C.firstIndex
  secondCover : b.IsCover (p.right x) secondMap
    (C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap) C.secondIndex
  semisimple₁ : DiagramSemisimple A
  semisimple₂ : DiagramSemisimple Z
  transport : ∀ σ : Gal(SeparableClosure k/k), Nonempty (DiagramTransport C
    (first (π.proj σ)).val (second (π.proj σ)).val ((F.left x).G.action (π.proj σ)).val
    ((F.right x).action (π.proj σ)).val (p.barAction (π.proj σ)).val)

namespace CoverAt
variable {p x} (Q : p.CoverAt x)

/-- The induced compatibility on integral lattices and on the finite quotient. -/
structure Compatible : Prop where
  projection : Q.T.f = S.i.comp S.j
  coroot₁ : ∀ i, Q.T.e₁ (Q.A.datum.coroot i) = (F.left x).G.datum.datum.coroot (Q.C.firstIndex i)
  coroot₂ : ∀ i, Q.C.h.symm (Q.T.e₂ (Q.Z.datum.coroot i)) =
    (F.right x).datum.datum.coroot (Q.C.secondIndex i)
  based₁ : ∀ γ, (Q.first γ).val.indexEquiv '' Q.A.simple = Q.A.simple
  based₂ : ∀ γ, (Q.second γ).val.indexEquiv '' Q.Z.simple = Q.Z.simple
  transport : ∀ γ, Nonempty (DiagramTransport Q.C (Q.first γ).val (Q.second γ).val
    ((F.left x).G.action γ).val ((F.right x).action γ).val (p.barAction γ).val)
  star₁ : ∀ γ y, Q.T.e₁ ((Q.first γ).val.coweightEquiv.symm y) =
    ((F.left x).G.action γ).val.coweightEquiv.symm (Q.T.e₁ y)
  star₂ : ∀ γ y, Q.C.h.symm (Q.T.e₂ ((Q.second γ).val.coweightEquiv.symm y)) =
    ((F.right x).action γ).val.coweightEquiv.symm (Q.C.h.symm (Q.T.e₂ y))

def covers (r : Q.Compatible) : F.Covers x Q.A Q.Z where
  T := Q.T
  table := Q.table
  C := Q.C
  quotient := Q.quotient
  projection := r.projection
  twist := Q.twist
  barred := Q.barred
  coroot₁ := r.coroot₁
  coroot₂ := r.coroot₂
  semisimple₁ := Q.semisimple₁
  semisimple₂ := Q.semisimple₂
  first := Q.first.onDatum
  second := Q.second.onDatum
  ambientAction := p.barAction.onDatum
  based₁ := r.based₁
  based₂ := r.based₂
  transport := r.transport
  star₁ := r.star₁
  star₂ := r.star₂

/-- The same diagram expressed directly in the pinning coordinates. -/
def LieDiagram : Prop :=
  ∃ L : DiagramLieData (p.left x).pinned Q.a.pinned (p.right x).pinned Q.b.pinned p.G.pinned,
    L.D = D ∧ L.E = B ∧ HEq L.T Q.T ∧ HEq L.P Q.table ∧ HEq L.C Q.C ∧
    L.firstMap = Q.firstMap ∧ L.secondMap = Q.secondMap

end CoverAt
end EllipticRootFamily.Pinnings

/-- The pinnings and transport of the selected pair give both the finite
root diagram and its realization with the original group morphisms. -/
def PinnedRootCoversStatement (k Γ : Type) [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ (π : UnramifiedQuotient k Γ) (S : EllipticRootBase D K B Γ E) (F : EllipticRootFamily S)
    (p : F.Pinnings π) (x : F.diagram.Common) (Q : p.CoverAt x), Q.Compatible ∧ Q.LieDiagram

end Langlands.Endoscopy.Weighted
