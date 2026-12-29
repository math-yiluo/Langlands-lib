import Langlands.Stabilization.Geometric.MatrixLeviExtensions
import Langlands.Stabilization.Geometric.UnipotentPositionWeights
import Langlands.Stabilization.Geometric.UnipotentExtensionClasses

/-! # Classification of one-place Levi extensions by the matrix automorphisms -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t s

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

namespace LeviPlacement

variable {W : Type s} [Group W] [TopologicalSpace W] {G R : MatrixLGroup W}
    (B : LeviPlacement G R)

/-- A list of extensions in matrix coordinates, with one entry per central
coset and embedded group. The indices need not yet be grouped into orbits. -/
structure ListData (ι : Type*) where
  datum : ι → StandardEndoscopicDatum G
  incidence : ∀ i, B.IsExtension (datum i)
  unique : Function.Injective (fun i => extensionMark (datum i))
  complete : ∀ D, B.IsExtension D → ∃ i, extensionMark (datum i) = extensionMark D

namespace ListData

variable {B} {ι : Type*} (L : B.ListData ι)

def lookup : ι ≃ B.Extension :=
  Equiv.ofBijective (fun i => ⟨_,L.datum i,L.incidence i,rfl⟩) (by
    constructor
    · exact fun _ _ h => L.unique (congrArg Subtype.val h)
    · rintro ⟨_,D,hD,rfl⟩
      obtain ⟨i,hi⟩ := L.complete D hD
      exact ⟨i,Subtype.ext hi⟩)

theorem center (i : ι) :
    barredCentreOrder (L.datum i) = barredCentreOrder (B.ambient (L.lookup i)) := by
  apply barredCentreOrder_move (x := 1) G.dual.one_mem
  rw [ExtensionMark.move_one,B.mark_ambient]
  rfl

theorem weight (i : ι) : (iLevi (L.datum i) B.datum : ℂ) = B.weight (L.lookup i) := by
  rw [B.weight_eq,← L.center]
  simp [iLevi,(L.incidence i).1,div_eq_mul_inv,mul_comm]

end ListData

/-- A finite outer action represented by conjugating the extension marks.
The surjection is from the stabilizer of the fixed Levi mark. -/
structure Action (A : MarkedAction.{u}) extends B.ListData A.space where
  project : B.automorphisms →* A.group
  onto : Function.Surjective project
  kernel : ∀ x, project x = 1 ↔ x.val ∈ B.inner
  transport : ∀ x i, (extensionMark (datum i)).move x.val = extensionMark (datum (project x • i))

namespace Action

variable {B} {A : MarkedAction.{u}} (T : B.Action A)

abbrev base := T.lookup A.point

theorem mem_orbit (i : A.space) :
    i ∈ MulAction.orbit A.group A.point ↔ B.related T.base (T.lookup i) := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨x,rfl⟩ := T.onto g
    exact ⟨x,T.transport x A.point⟩
  · rintro ⟨x,hx⟩
    exact ⟨T.project x,T.unique ((T.transport x A.point).symm.trans hx)⟩

/-- The same permutation is obtained from any two lifts differing by an
inner element, directly from the matrix action. -/
theorem smul_eq {x y : B.automorphisms} (h : x.val⁻¹ * y.val ∈ B.inner) (i : A.space) :
    T.project x • i = T.project y • i := by
  apply T.unique
  change extensionMark _ = extensionMark _
  rw [← T.transport,← T.transport]
  have he := B.move_inner (T.incidence i) h
  have hx := congrArg (fun m => ExtensionMark.move m x.val) he
  simpa only [← ExtensionMark.move_mul,mul_inv_cancel_left] using hx.symm

end Action

/-- One marked action for each chosen representative of the pairs in (9.14).
Coverage and separation are tested on the marks by matrix conjugation. -/
structure Representatives {ι : Type t} (P : ι → LeviPairOrbit.{u}) where
  action : ∀ g, B.Action (P g).extensions
  cover : ∀ e : B.Extension, ∃ g, B.related (action g).base e
  separate : ∀ g h, B.related (action g).base (action h).base → g = h

namespace Representatives

variable {B} {ι : Type t} {P : ι → LeviPairOrbit.{u}} (Y : B.Representatives P)

def classes : ι ≃ Quotient B.orbits :=
  Equiv.ofBijective (fun g => Quotient.mk B.orbits (Y.action g).base) (by
    constructor
    · exact fun g h he => Y.separate g h (Quotient.exact he)
    · intro z
      induction z using Quotient.inductionOn with
      | _ e =>
        obtain ⟨g,hg⟩ := Y.cover e
        exact ⟨g,Quotient.sound hg⟩)

variable {J : Type v} (L : B.ListData J)

def classify (e : J) : ι := Y.classes.symm (Quotient.mk B.orbits (L.lookup e))

def identify (g : ι) : (P g).extensions.space ≃ J :=
  (Y.action g).lookup.trans L.lookup.symm

theorem class_iff (e : J) (g : ι) :
    Y.classify L e = g ↔ B.related (Y.action g).base (L.lookup e) := by
  rw [classify, Equiv.symm_apply_eq]
  exact ⟨fun h => Quotient.exact h.symm,fun h => (Quotient.sound h).symm⟩

theorem orbit (g : ι) (i : (P g).extensions.space) :
    i ∈ MulAction.orbit (P g).extensions.group (P g).extensions.point ↔
      Y.classify L (Y.identify L g i) = g := by
  rw [Y.class_iff, (Y.action g).mem_orbit]
  simp only [identify,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem center (e : J) :
    barredCentreOrder (L.datum e) =
      barredCentreOrder ((Y.action (Y.classify L e)).datum (P (Y.classify L e)).extensions.point) := by
  rw [L.center,(Y.action _).toListData.center]
  exact (B.centre_eq ((Y.class_iff L e _).mp rfl)).symm

/-- The two centre orders for the representatives suffice for every individual
extension, by conjugacy invariance of the fixed-centre index. -/
structure Indices : Prop where
  ambient : ∀ g, barredCentreOrder ((Y.action g).datum (P g).extensions.point) = (P g).centerG
  levi : ∀ g, barredCentreOrder B.datum = (P g).centerR

theorem coefficient (I : Y.Indices) (e : J) :
    (iLevi (L.datum e) B.datum : ℂ) = (P (Y.classify L e)).extensionCoefficient := by
  rw [L.weight,B.weight_eq,← L.center,Y.center,I.ambient,I.levi (Y.classify L e)]
  rfl

end Representatives
end LeviPlacement

namespace ProperTransfers

attribute [local instance] EllipticRepresentatives.group EllipticRepresentatives.topology
  EllipticRepresentatives.localGroup EllipticRepresentatives.localTopology

variable {F : Type} [Field F] [NumberField F] {A : GlobalKGroup F}
    {Z : GlobalCentralTorus A} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (P : ProperTransfers.{0,0,0,0} D)
    {W : Type s} [Group W] [TopologicalSpace W] {G : MatrixLGroup W}

/-- The identification of the fixed endoscopic centres respects the
ambient subgroups. A principal term has the full ambient group. -/
def RealizesCentre (d : StandardEndoscopicDatum G) : Option P.reps.Index → Prop
  | none => d.group = G.group
  | some i =>
    let e := (P.reps.datum i).datum
    ∃ f : fixedH d ≃* fixedH e,
      ((fixedG G.untwisted).subgroupOf (fixedH d)).map f.toMonoidHom =
        (fixedG P.reps.L.untwisted).subgroupOf (fixedH e)

variable {P}

theorem GlobalWeights.center_eq (U : P.GlobalWeights) (d : StandardEndoscopicDatum G)
    (i : Option P.reps.Index) (h : P.RealizesCentre d i) :
    barredCentreOrder d = (U.orders i).center := by
  cases i with
  | none =>
    have he : fixedH d = fixedG G.untwisted :=
      congrArg ExtensionMark.fixed (show d.group = G.group from h)
    unfold barredCentreOrder
    rw [he,Subgroup.relIndex_self]
    rfl
  | some i =>
    obtain ⟨f,hf⟩ := h
    have he := Subgroup.index_map_equiv ((fixedG G.untwisted).subgroupOf (fixedH d)) f
    exact he.symm.trans (congrArg Subgroup.index hf)

end ProperTransfers

namespace CoefficientCase.IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {S : Finset (Place F)}
    {p : A.ζ.Part A.V} {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    {W : Type s} [Group W] [TopologicalSpace W] {G M : MatrixLGroup W}
    {B : LeviPlacement G M}

/-- Read the two indices at the base positions using the order identities
of `OrbitPositions.ofWeights`. -/
theorem extensionIndices {E : LeviOrbitFamily.{0,0}} (b : E.Class)
    (Y : B.Representatives (E.pair b))
    (levi : E.LeviPositions ↪ R.Position) (group : E.GroupPositions ↪ H.FlagPosition R K)
    (U : A.C.proper.GlobalWeights) (V : ∀ j, (R.X.atLevi j).C.proper.GlobalWeights)
    (ambient : ∀ z : E.GroupPositions, let P := E.pair z.1.1 z.1.2
      U.orders (groupDatum (group z)) = ⟨P.kernelRatio,P.centerG,Nat.card P.outer.group⟩)
    (descent : ∀ (z : E.LeviPositions) g, let P := E.pair z.1 g
      (V (levi z).1).orders (levi z).2 = ⟨P.kernelRatio,P.centerR,Nat.card P.restrict.ker⟩)
    (hG : ∀ g, A.C.proper.RealizesCentre
      ((Y.action g).datum (E.pair b g).extensions.point)
      (groupDatum (group ⟨⟨b,g⟩,(E.flagBase ⟨b,g⟩).2⟩)))
    (hR : let j := levi ⟨b,(E.productBase b).2⟩
      (R.X.atLevi j.1).C.proper.RealizesCentre B.datum j.2) : Y.Indices where
  ambient g := (U.center_eq _ _ (hG g)).trans
    (congrArg TransferOrders.center (ambient ⟨⟨b,g⟩,(E.flagBase ⟨b,g⟩).2⟩))
  levi g := ((V (levi ⟨b,(E.productBase b).2⟩).1).center_eq _ _ hR).trans
    (congrArg TransferOrders.center (descent ⟨b,(E.productBase b).2⟩ g))

end CoefficientCase.IdentityAuxiliaries
end Langlands.Stabilization.Geometric
