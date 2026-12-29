import Langlands.Stabilization.Geometric.ArithmeticExtensionRows

/-! # Extension orbits with the global cocycle retained -/

noncomputable section
open Langlands.Global
open scoped Classical Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

namespace ExtensionMark

variable {W : Type} [Group W] (G : MatrixLGroup W)

/-- Barred centre order read from the embedded subgroup. -/
def order (H : Subgroup (ComplexGL G.n × W)) := (fixedG G.untwisted).relIndex (fixed H)

theorem order_move (t : ExtensionMark W G.n) (x : G.dual) :
    order G (t.move x.val).group = order G t.group := by
  have h : ConjAct.toConjAct (MonoidHom.inl _ W x.val) • G.group = G.group :=
    Subgroup.conj_smul_eq_self_of_mem (H := G.group)
      (h := MonoidHom.inl _ W x.val) x.property
  have he := Subgroup.relIndex_map_map_of_injective (fixed G.group) (fixed t.group)
    (f := (MulAut.conj x.val).toMonoidHom) (MulAut.conj x.val).injective
  rw [fixed_move,fixed_move,h] at he
  exact he

end ExtensionMark

variable {F : Type} [Field F] [NumberField F]

namespace ProperTransfers

attribute [local instance] EllipticRepresentatives.group EllipticRepresentatives.topology
  EllipticRepresentatives.localGroup EllipticRepresentatives.localTopology

variable {N : GlobalKGroup F} {Z : GlobalCentralTorus N} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (P : ProperTransfers.{0,0,0,0} D) {W : Type} [Group W] (G : MatrixLGroup W)
    (H : Subgroup (ComplexGL G.n × W))

/-- Identify fixed centres including the ambient subgroup, without
requiring any particular representative of a cocycle. -/
def IdentifiesCentre : Option P.reps.Index → Prop
  | none => H = G.group
  | some i =>
    let e := (P.reps.datum i).datum
    ∃ f : ExtensionMark.fixed H ≃* fixedH e,
      ((fixedG G.untwisted).subgroupOf (ExtensionMark.fixed H)).map f.toMonoidHom =
        (fixedG P.reps.L.untwisted).subgroupOf (fixedH e)

variable {P G H}

theorem GlobalWeights.order_eq (U : P.GlobalWeights) (i : Option P.reps.Index)
    (h : P.IdentifiesCentre G H i) : ExtensionMark.order G H = (U.orders i).center := by
  cases i with
  | none =>
    change H = G.group at h
    subst H
    exact Subgroup.relIndex_self (fixedG G.untwisted)
  | some i =>
    obtain ⟨f,hf⟩ := h
    have he := Subgroup.index_map_equiv ((fixedG G.untwisted).subgroupOf (ExtensionMark.fixed H)) f
    exact he.symm.trans (congrArg Subgroup.index hf)

end ProperTransfers

variable [DecidableEq (Place F)] {A B : CoefficientCase.{0,0,0,0} F}
    {q : FinitePlace F} {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}

namespace ArithmeticRow

variable (J : ArithmeticRow A B q U a m)

/-- The ambient matrix group pulled back to the Levi Weil group uses
the Levi localizations, with the global local-triviality condition. -/
abbrev AmbientDatum := GlobalStandardEndoscopicDatum J.ambientL J.M.localization

def ambientMark (d : J.AmbientDatum) : ExtensionMark J.M.W J.ambientL.n :=
  ⟨d.datum.group,(fun z => (show ComplexGL J.ambientL.n from d.datum.s) * z) ''
    (center J.ambientL : Set _)⟩

namespace Inclusion

variable {J} (ι : J.Inclusion)

def embedded := (J.D.datum.group.subgroupOf J.M.L.group).map
  (J.ambientL.group.subtype.comp ι.map)

def dual : J.M.L.dual →* ComplexGL J.ambientL.n :=
  (MonoidHom.fst _ _).comp ((J.ambientL.group.subtype.comp ι.map).comp
    (((MonoidHom.inl _ J.M.W).comp J.M.L.dual.subtype).codRestrict J.M.L.group
      fun x => x.property))

def mark : ExtensionMark J.M.W J.ambientL.n :=
  let s : J.M.L.dual := ⟨J.D.datum.s, by simpa [MatrixLGroup.untwisted] using J.D.datum.s_mem⟩
  let T := ((neutral (fixedH J.D.datum)).subgroupOf J.M.L.dual).map ι.dual
  ⟨ι.embedded,(fun z => ι.dual s * z) '' ((center J.ambientL : Set _) * (T : Set _))⟩

abbrev stabilizer := ι.mark.stabilizer J.ambientL.dual

def IsExtension (d : J.AmbientDatum) : Prop :=
  d.datum.IsElliptic ∧ (J.ambientMark d).elements ⊆ ι.mark.elements ∧
    d.datum.group.carrier = (MonoidHom.inl (ComplexGL J.ambientL.n) J.M.W ''
      (show Subgroup (ComplexGL J.ambientL.n) from d.datum.dual).carrier) * (ι.embedded : Set _)

abbrev Extension := {t : ExtensionMark J.M.W J.ambientL.n //
  ∃ d, ι.IsExtension d ∧ J.ambientMark d = t}

structure Enumeration (E : Type) where
  datum : E → J.AmbientDatum
  incidence : ∀ e, ι.IsExtension (datum e)
  unique : Function.Injective (fun e => J.ambientMark (datum e))
  complete : ∀ d, ι.IsExtension d → ∃ e, J.ambientMark (datum e) = J.ambientMark d

variable {ι} {E : Type}

def Enumeration.lookup (L : ι.Enumeration E) : E ≃ ι.Extension :=
  Equiv.ofBijective (fun e => ⟨_,L.datum e,L.incidence e,rfl⟩) (by
    constructor
    · exact fun _ _ he => L.unique (congrArg Subtype.val he)
    · rintro ⟨_,d,hd,rfl⟩
      obtain ⟨e,h⟩ := L.complete d hd
      exact ⟨e,Subtype.ext h⟩)

variable (ι)

/-- Matrix realization of the finite actions at the chosen representatives. -/
structure Actions {I : Type} (P : I → LeviPairOrbit.{0}) where
  position : ∀ g, (P g).extensions.space ≃ ι.Extension
  project : ∀ g, ι.stabilizer →* (P g).extensions.group
  onto : ∀ g, Function.Surjective (project g)
  kernel : ∀ g x, project g x = 1 ↔ MonoidHom.inl _ J.M.W x.val ∈ ι.embedded
  transport : ∀ g x i, (position g i).val.move x.val = (position g (project g x • i)).val
  cover : ∀ e : ι.Extension, ∃ g, ∃ x : ι.stabilizer,
    (position g (P g).extensions.point).val.move x.val = e.val
  separate : ∀ g h (x : ι.stabilizer), (position g (P g).extensions.point).val.move x.val =
    (position h (P h).extensions.point).val → g = h

namespace Actions

variable {ι} {I : Type} {P : I → LeviPairOrbit.{0}} (Y : ι.Actions P) (L : ι.Enumeration E)

abbrev base (g : I) := Y.position g (P g).extensions.point

def identify (g : I) : (P g).extensions.space ≃ E := (Y.position g).trans L.lookup.symm

def classify (e : E) : I := (Y.cover (L.lookup e)).choose

theorem class_iff (e : E) (g : I) : Y.classify L e = g ↔
    ∃ x : ι.stabilizer, (Y.base g).val.move x.val = (L.lookup e).val := by
  have hc : ∃ x : ι.stabilizer, (Y.base (Y.classify L e)).val.move x.val = (L.lookup e).val :=
    (Y.cover (L.lookup e)).choose_spec
  constructor
  · rintro rfl
    exact hc
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hc
    apply Y.separate _ _ (x⁻¹*y)
    change (Y.base _).val.move (x.val⁻¹ * y.val) = (Y.base g).val
    rw [ExtensionMark.move_mul,hy,← hx,← ExtensionMark.move_mul,inv_mul_cancel,
      ExtensionMark.move_one]

theorem orbit (g : I) (i : (P g).extensions.space) :
    i ∈ MulAction.orbit (P g).extensions.group (P g).extensions.point ↔
      Y.classify L (Y.identify L g i) = g := by
  rw [Y.class_iff]
  simp only [identify,Equiv.trans_apply,Equiv.apply_symm_apply]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := Y.onto g z
    exact ⟨x,Y.transport g x _⟩
  · rintro ⟨x,hx⟩
    exact ⟨Y.project g x,(Y.position g).injective
      (Subtype.ext ((Y.transport g x _).symm.trans hx))⟩

theorem coefficient (e : E) : (iLevi (L.datum e).datum J.D.datum : ℂ) =
    (ExtensionMark.order J.M.L J.D.datum.group : ℂ) /
      ExtensionMark.order J.ambientL (Y.base (Y.classify L e)).val.group := by
  obtain ⟨x,hx⟩ := (Y.class_iff L e _).mp rfl
  have he := ExtensionMark.order_move J.ambientL (Y.base (Y.classify L e)).val
    ⟨x.val,x.property.1⟩
  change ExtensionMark.order _ ((Y.base _).val.move x.val).group = _ at he
  rw [hx] at he
  change barredCentreOrder (L.datum e).datum = _ at he
  rw [← he]
  change _ = (barredCentreOrder J.D.datum : ℂ) / _
  simp [iLevi,(L.incidence e).1,div_eq_mul_inv,mul_comm]

end Actions
end Inclusion
end ArithmeticRow
end Langlands.Stabilization.Geometric
