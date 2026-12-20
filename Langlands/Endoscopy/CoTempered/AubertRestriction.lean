import Langlands.Endoscopy.Classification.LocalAubert

/-! # Restriction of the co-tempered packet pairing along a Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {F : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow F x) (J : B.Duality)

/-- The sign correcting the old pairing in the coordinates of the swapped parameter. -/
def overlapSign (s : A (B.P x).I) : ℂ :=
  (B.P x).family.overlapCharacter F.dual (fun j => (X.weights j).classes) X.iso
    ((B.P x).family.centralRelations.mkQ s)

/-- An occurrence matching for the packet constructed by duality. -/
def AssignedBy (e : X.swap.old.Occ ≃ (B.packet x).Occ) : Prop :=
  (∀ j, (B.packet x).label (e j) = (X.packet J).label j) ∧
    ∀ j s, (B.packet x).pairing (e j) s = (X.packet J).pairing j s

variable (p : B.Presentation x) (Y : B.AubertRow F p.residual)
    (q : B.Presentation X.swap.original)

/-- The index transport on the residual packet along the equality of its two keys. -/
def residualEquiv (h : q.residual = Y.swap.original) :
    (B.packet q.residual).Occ ≃ Y.swap.old.Occ :=
  Equiv.cast (congrArg (fun z => (B.packet z).Occ) h)

/-- Commutation of restriction and swap on the component quotients. -/
def Aligned (h : q.residual = Y.swap.original) : Prop :=
  ∀ s : A (B.P p.residual).I, ∃ t : A (B.P q.residual).I,
    X.swap.quotient ((B.P x).family.centralRelations.mkQ (BlockProjection.pad p.keep s)) =
      (B.P X.swap.original).family.centralRelations.mkQ (BlockProjection.pad q.keep t) ∧
    Y.swap.quotient ((B.P p.residual).family.centralRelations.mkQ s) =
      (congrArg (fun z => (B.P z).family.Full) h) ▸
        (B.P q.residual).family.centralRelations.mkQ t

/-- The duals of the tempered constituents give a direct sum on the
co-tempered induction. The label on each term is defined before matching
the ambient packet. -/
def DualSplits (R : D.Operators) (h : q.residual = Y.swap.original)
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ) (Nt : q.Counts) : Prop :=
  ∀ d : (B.packet q.residual).Occ, Nonempty (Summands
    (R.ind p ((B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))))
    (fun b : Nt.Summand ((B.packet q.residual).label d) =>
      ((B.group x).model ((X.packet J).label (Nt.matchOcc ⟨d,b⟩))).representation))

/-- Alignment of the parameter decompositions, and compatibility of the
representation-theoretic duality with induction of tempered constituents. -/
def DualInduction (R : D.Operators) : Prop :=
  ∀ p : B.Presentation x, ∃ (Y : B.AubertRow F p.residual) (q : B.Presentation X.swap.original)
    (h : q.residual = Y.swap.original), q.t = p.t ∧ Aligned X p Y q h ∧
    Y.Assigned J ∧ B.TemperedSubset Y.swap.original ∧
      ∀ (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ), AssignedBy Y J e₀ →
        ∀ Nt : q.Counts, R.Realizes q Nt → DualSplits X J p Y q R h e₀ Nt

/-- The overlap sign restricts, and the passage to dual constituents
preserves separation by characters and gives the required local splitting. -/
def AubertRestrictionStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {F : InfinitesimalData.{u,v,w,l} B.C}
    {x : Key K} (X : B.AubertRow F x) (p : B.Presentation x)
    (Y : B.AubertRow F p.residual) (s : A (B.P p.residual).I),
      overlapSign X (BlockProjection.pad p.keep s) = overlapSign Y s) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param),
    let B := L.table G.extension
    let R := L.ops G.extension
    let x := G.key ψ
    ∀ {F : InfinitesimalData.{u,v,w,l} B.C} (X : B.AubertRow F x) (J : B.Duality),
      X.Assigned J →
        (Function.Injective (B.packet X.swap.original).pairing →
          Function.Injective (B.packet x).pairing) ∧
        (L.PacketInput G → DualInduction X J R → R.Compatible x)

end Langlands.Endoscopy.CoTempered
