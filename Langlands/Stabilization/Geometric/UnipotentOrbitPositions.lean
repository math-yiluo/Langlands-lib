import Langlands.Stabilization.Geometric.UnipotentFlagParameters

/-! Separate the geometry of the positions from the transport of stable labels. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w r t

namespace Langlands.Stabilization.Geometric

namespace LeviOrbitFamily

variable (E : LeviOrbitFamily.{u,t})

abbrev LeviPositions := Σ b, (E.inner b).levis.Orbit × (E.ambient b).relative.Orbit
abbrev GroupPositions := Σ z : E.Extension, (E.pair z.1 z.2).Left

end LeviOrbitFamily

namespace CoefficientCase.IdentityAuxiliaries

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {p : A.ζ.Part A.V}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}

/-- The geometric classification on the two sides before inserting labels. -/
structure OrbitPositions (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S) where
  E : LeviOrbitFamily.{u,max u r}
  levi : E.LeviPositions ↪ R.Position
  group : E.GroupPositions ↪ H.FlagPosition R K
  original : ∀ z, R.ordersAt (levi z).1 = (E.inner z.1).orders
  prime : ∀ z, H.flagOrdersAt R K (group z) = (E.pair z.1.1 z.1.2).prime.orders
  leviWeight : ∀ z g, R.positionWeight (levi z) = (E.pair z.1 g).leviCoefficient
  groupWeight : ∀ z, (H.flagWeightAt R K (group z) : ℂ) = (E.pair z.1.1 z.1.2).groupCoefficient

namespace OrbitPositions

/-- Transported labels on each individual position. Only the position
is prescribed. The incoming data need no maps of the two total sums. -/
structure Labels (D : H.OrbitPositions R K) (L : H.Sources R K) where
  I : D.E.Class → Type (max u r)
  product : ∀ z : D.E.LeviPositions, I z.1 × D.E.Label z.1 ↪
    {a : L.base.Parameter // L.base.position a = D.levi z}
  flag : ∀ z : D.E.GroupPositions, I z.1.1 × D.E.Label z.1.1 ↪
    {a : L.FlagParameter // L.position a = D.group z}

namespace Labels

variable {D : H.OrbitPositions R K} (P : D.Labels L)

def products : D.E.Products P.I ↪ L.base.Parameter where
  toFun a := (P.product ⟨a.1.1,a.2.2⟩ (a.1.2,a.2.1)).val
  inj' := by
    rintro ⟨⟨b,i⟩,l,w⟩ ⟨⟨b',i'⟩,l',w'⟩ h
    have he := D.levi.injective (((P.product ⟨b,w⟩ (i,l)).property.symm.trans
      (congrArg L.base.position h)).trans (P.product ⟨b',w'⟩ (i',l')).property)
    obtain ⟨rfl,rfl⟩ := Sigma.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((P.product ⟨b,w⟩).injective (Subtype.ext h))
    rfl

def flags : D.E.Flags P.I ↪ L.FlagParameter where
  toFun a := (P.flag ⟨⟨a.1.1.1,a.1.2⟩,a.2.2⟩ (a.1.1.2,a.2.1)).val
  inj' := by
    rintro ⟨⟨⟨b,i⟩,g⟩,l,w⟩ ⟨⟨⟨b',i'⟩,g'⟩,l',w'⟩ h
    have he := D.group.injective (((P.flag ⟨⟨b,g⟩,w⟩ (i,l)).property.symm.trans
      (congrArg L.position h)).trans (P.flag ⟨⟨b',g'⟩,w'⟩ (i',l')).property)
    obtain ⟨heg,hw⟩ := Sigma.mk.inj he
    obtain ⟨rfl,rfl⟩ := Sigma.mk.inj heg
    obtain rfl := eq_of_heq hw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((P.flag ⟨⟨b,g⟩,w⟩).injective (Subtype.ext h))
    rfl

theorem products_position (a : D.E.Products P.I) :
    L.base.position (P.products a) = D.levi ⟨a.1.1,a.2.2⟩ := (P.product _ _).property

theorem flags_position (a : D.E.Flags P.I) :
    L.position (P.flags a) = D.group ⟨⟨a.1.1.1,a.1.2⟩,a.2.2⟩ := (P.flag _ _).property

/-- Relatedness is a condition on the enlarged stable labels, before
restriction to nonzero coefficients or weighting by local integrals. -/
structure Aligned (X : C.Resolved) : Prop where
  products : ∀ m i, StableLeviLabel.Related X (P.products ⟨m,i⟩).2.stableLabel
    (P.products ⟨m,D.E.productBase m.1⟩).2.stableLabel
  flags : ∀ z i, StableLeviLabel.Related X (L.stableLabel (P.flags ⟨z,i⟩))
    (P.products ⟨z.1,D.E.productBase z.1.1⟩).2.stableLabel

/-- Insert labels at the classified positions and recover the source
geometry with both sets of orders and both transfer weights. -/
def geometry (ha : P.Aligned X) : SourceGeometry X L where
  E := D.E
  I := P.I
  product := P.products.trans L.base.parameters.symm.toEmbedding
  flag := P.flags.trans L.flagParameters.symm.toEmbedding
  products m i := by
    simp only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,L.base.label_at]
    exact ha.products m i
  flags z i := by
    simp only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,L.base.label_at,L.label_at]
    exact ha.flags z i
  original m i := by
    refine (L.base.orders_at (P.products ⟨m,i⟩)).trans ?_
    exact (congrArg (fun z => R.ordersAt z.1) (P.products_position ⟨m,i⟩)).trans
      (D.original ⟨m.1,i.2⟩)
  prime z i := by
    refine (L.orders_at (P.flags ⟨z,i⟩)).trans ?_
    rw [P.flags_position]
    exact D.prime _
  levi m g i := by
    refine (L.base.weight_at (P.products ⟨m,i⟩)).trans ?_
    rw [P.products_position]
    exact D.leviWeight ⟨m.1,i.2⟩ g
  group z i := by
    refine (congrArg (fun x : ℚ => (x : ℂ)) (L.weight_at (P.flags ⟨z,i⟩))).trans ?_
    rw [P.flags_position]
    exact D.groupWeight _

theorem product_mem (ha : P.Aligned X) (a : R.SourceIndex) :
    a ∈ Set.range (P.geometry ha).product ↔
      ∃ z l, (P.product z l).val = L.base.parameters a := by
  constructor
  · rintro ⟨⟨⟨b,i⟩,l,w⟩,rfl⟩
    exact ⟨⟨b,w⟩,(i,l),(L.base.parameters.apply_symm_apply _).symm⟩
  · rintro ⟨⟨b,w⟩,⟨i,l⟩,h⟩
    exact ⟨⟨⟨b,i⟩,l,w⟩,(congrArg L.base.parameters.symm h).trans
      (L.base.parameters.symm_apply_apply a)⟩

theorem flag_mem (ha : P.Aligned X) (a : H.FlagIndex R K) :
    a ∈ Set.range (P.geometry ha).flag ↔
      ∃ z l, (P.flag z l).val = L.flagParameters a := by
  constructor
  · rintro ⟨⟨⟨⟨b,i⟩,g⟩,l,w⟩,rfl⟩
    exact ⟨⟨⟨b,g⟩,w⟩,(i,l),(L.flagParameters.apply_symm_apply _).symm⟩
  · rintro ⟨⟨⟨b,g⟩,w⟩,⟨i,l⟩,h⟩
    exact ⟨⟨⟨⟨b,i⟩,g⟩,l,w⟩,(congrArg L.flagParameters.symm h).trans
      (L.flagParameters.symm_apply_apply a)⟩

end Labels
end OrbitPositions
end CoefficientCase.IdentityAuxiliaries
end Langlands.Stabilization.Geometric
