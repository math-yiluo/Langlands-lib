import Langlands.Endoscopy.CoTempered.AubertRestriction

/-! # Transfer of a splitting by the Aubert functor on the full group -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Packet

universe g r z j u v w i o a l

section Images
variable {G H : Type g} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {V V' : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {σ : Representation ℂ G V} {J : Type j} [Fintype J]
    {U U' : J → Type z} [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
    [∀ b, AddCommGroup (U' b)] [∀ b, Module ℂ (U' b)]
    {τ : ∀ b, Representation ℂ G (U b)}

/-- A functor on smooth representations of the full group. Only its values
on the old induction and the images of its summands are identified. -/
structure DualImages (S : Summands σ τ) (ρ : Representation ℂ H V')
    (π : ∀ b, Representation ℂ H (U' b)) where
  Q : ObjectProperty (SmoothRep.{0,g,r} ℂ G)
  smooth : IsSmooth σ
  mem : Q (SmoothRep.of σ smooth)
  partSmooth : ∀ b, IsSmooth (S.inc b).range.toRepresentation
  partMem : ∀ b, Q (SmoothRep.of _ (partSmooth b))
  F : Q.FullSubcategory ⥤ SmoothRep.{0,g,r} ℂ H
  [additive : F.Additive]
  total : (F.obj ⟨SmoothRep.of _ smooth, mem⟩).representation.Equiv ρ
  part : ∀ b, (F.obj ⟨SmoothRep.of _ (partSmooth b), partMem b⟩).representation.Equiv (π b)

attribute [instance] DualImages.additive
end Images

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {F : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow F x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow F p.residual) (q : B.Presentation X.swap.original) (R : D.Operators)

/-- Compare the duals of the old induction and of its irreducible summands
with the actual induction and the models of the dual labels. -/
def InductionImages (h : q.residual = Y.swap.original)
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ) (Nt : q.Counts)
    (St : R.Splitting q Nt) : Prop :=
  ∀ d : (B.packet q.residual).Occ, Nonempty (DualImages (St ((B.packet q.residual).toSupport d))
    (R.ind p ((B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))))
    (fun b : Nt.Summand ((B.packet q.residual).label d) =>
      ((B.group x).model ((X.packet J).label (Nt.matchOcc ⟨d,b⟩))).representation))

/-- Additivity carries the direct-sum identities to the specified models,
in particular to the dual labels in the swapped packet. -/
def DualSplittingStatement : Prop :=
  (∀ {G H : Type g} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {V V' : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {σ : Representation ℂ G V} {J : Type j} [Fintype J]
    {U U' : J → Type z} [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
    [∀ b, AddCommGroup (U' b)] [∀ b, Module ℂ (U' b)]
    {τ : ∀ b, Representation ℂ G (U b)} (S : Summands σ τ)
    (ρ : Representation ℂ H V') (π : ∀ b, Representation ℂ H (U' b)),
      DualImages S ρ π → Nonempty (Summands ρ π)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {F : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow F x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow F p.residual) (q : B.Presentation X.swap.original) (R : D.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    (Nt : q.Counts) (St : R.Splitting q Nt),
      InductionImages X J p Y q R h e₀ Nt St → DualSplits X J p Y q R h e₀ Nt

end Langlands.Endoscopy.CoTempered
