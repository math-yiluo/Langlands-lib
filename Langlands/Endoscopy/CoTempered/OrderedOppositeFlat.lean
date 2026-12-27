import Langlands.Endoscopy.CoTempered.OrderedFlat
import Langlands.Endoscopy.CoTempered.OrderedPositions

/-! # Testing the two normalized maps on the rational opposite parabolic -/

noncomputable section
open CategoryTheory Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily
open GenericIntertwining OrderedConnected OrderedPositions
universe g r

namespace OrderedOppositeFlat

variable {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {M : Subgroup G} (Q : LeviParabolic M) (K : OpenSubgroup G)
    {V W : Type (max (g+1) r)} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

def Covers : Prop := ∀ x : G, ∃ (p : Q.P) (k : K), x = p.val * k.val

/-- The inducing action is fixed on the projection of the intersection. -/
def Fixed (π : ℂ → Representation ℂ M V) : Prop :=
  ∀ z (p : Q.P), p.val ∈ K → π z (Q.split.projection p) = π 0 (Q.split.projection p)

variable {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}

/-- At zero only compare restrictions to the open subgroup. -/
def Extends (π : ℂ → Representation ℂ M V) (σ : ℂ → Representation ℂ M W)
    (a : X.representation.Equiv (Q.toParabolic.ind (π 0)))
    (b : Y.representation.Equiv (Q.toParabolic.ind (σ 0))) (f : X ⟶ Y) : Prop :=
  ∃ T : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (σ z)),
    (∀ (x : X) (k : K), Q.toParabolic.eval (σ 0) (T 0 (a x)) k.val =
      Q.toParabolic.eval (σ 0) (b (SmoothRep.hom f x)) k.val) ∧
    ∀ s, Q.Flat K.toSubgroup π s → ∀ k : K, ∀ φ : Module.Dual ℂ W,
      ContinuousAt (fun z => φ (Q.toParabolic.eval (σ z) (T z (s z)) k.val)) 0

def Along {π : Representation ℂ M V} {σ : Representation ℂ M W}
    (a : X.representation.Equiv (Q.toParabolic.ind π))
    (b : Y.representation.Equiv (Q.toParabolic.ind σ)) (f k : X ⟶ Y) : Prop :=
  ∃ (K : OpenSubgroup G) (α : ℂ → Representation ℂ M V) (β : ℂ → Representation ℂ M W)
    (ha : π = α 0) (hb : σ = β 0),
    Covers Q K ∧ Fixed Q K α ∧ Fixed Q K β ∧
    (∃ᶠ z in 𝓝[≠] (0 : ℂ), (Q.toParabolic.ind (α z)).IsIrreducible) ∧
    Extends Q K α β (X := X) (Y := Y) (ha ▸ a) (hb ▸ b) f ∧
    Extends Q K α β (X := X) (Y := Y) (ha ▸ a) (hb ▸ b) k

end OrderedOppositeFlat

open OrderedOppositeFlat
namespace OrderedPositions.Position
set_option maxHeartbeats 5100000
set_option backward.isDefEq.respectTransparency.types false

variable {F G H L M : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group L] [TopologicalSpace L] [Group M] [TopologicalSpace M]
    {E : RationalRealization F G} {e : G ≃ₜ* H}
    {A : ParabolicModel H M} {B : ParabolicModel G L} (D : Position E e A B)

abbrev oppositeQ : LeviParabolic D.P.M :=
  ⟨D.P.oppositeP, D.P.oppositeU, D.P.oppositeDecomp, D.P.oppositeClosed⟩

def OnOpposite (τ Z : FinRep.{g,r} L) (t : OrderedSections.Comparison.{g,max (g+1) r} D.target)
    (f k : space B τ ⟶ ((D.P.realizedOppositeInductionAction D.m).obj Z).obj) : Prop :=
  Along D.oppositeQ (π := (pull D.m τ).obj.representation)
    (σ := (pull D.m Z).obj.representation) (SmoothRep.equivOfIso (D.μ τ t))
    (Representation.Equiv.refl _) f k

/-- Test the Aubert image and the actual opposite normalized operator before
the extension to a self-map. Both lines induce from the same opposite parabolic. -/
def FlatTest (Y : FinRep.{g,r} M) (τ : FinRep.{g,r} L) {w : A.Lift} {w' : B.Lift}
    (T : ParabolicModel.Operator Y.obj.representation w)
    (U : ParabolicModel.Operator τ.obj.representation w')
    (h : RationalAubertOppositeInductionStatement.{g,r}) : Prop :=
  let X := pull D.k (pull w.act.symm Y)
  let τw := pull w'.act.symm τ
  let DL := (D.P.realizeLevi D.m).aubertAction.{g,r}
  ∃ (s : OrderedSections.Comparison.{g,max (g+1) r} D.source)
    (t : OrderedSections.Comparison.{g,max (g+1) r} D.target)
    (u : DL.obj X ≅ τw) (v : DL.obj (pull D.k Y) ≅ τ)
    (m : (space A Y).HasFiniteLength) (n : (space B τ).HasFiniteLength),
    let W : FinRep.{g,r} G := pull e ⟨space A Y, m⟩
    let V : FinRep.{g,r} G := ⟨space B τ, n⟩
    let J := D.P.realizedOppositeInductionAction.{g,r} D.m
    let N := D.P.realizedOppositeInductionIso D.m h
    let b : W ≅ (D.P.realizedInductionAction D.m).obj (pull D.k Y) :=
      ObjectProperty.isoMk _ (D.b Y s)
    let μ : V ≅ J.obj τ := ObjectProperty.isoMk _ (D.μ τ t)
    let P : W ⟶ (D.P.realizedInductionAction D.m).obj X :=
      ObjectProperty.homMk (D.original Y T s)
    let a := E.aubertAction.mapIso b ≪≫ (N.app (pull D.k Y) ≪≫ J.mapIso v) ≪≫ μ.symm
    D.OnOpposite τ τw t (dualMap E.aubertAction a (N.app X ≪≫ J.mapIso u) P).hom
      (D.opposite τ U t)

end OrderedPositions.Position

set_option maxHeartbeats 3400000 in
/-- The intersection condition gives flat extensions. At a packet position
the subgroup tests give the required deformation of the actual operators. -/
def OrderedOppositeFlatStatement : Prop :=
  (∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M : Subgroup G} (Q : LeviParabolic M) (K : OpenSubgroup G)
    {V : Type (max (g+1) r)} [AddCommGroup V] [Module ℂ V] (π : ℂ → Representation ℂ M V),
    Covers Q K → Fixed Q K π → Q.FlatPicture K.toSubgroup π) ∧
  (OrderedFlatStatement.{g,r} → OrderedCompactStatement.{g,r} →
    ∀ {F G H L M : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
      [LocallyCompactSpace G] [NonarchimedeanGroup G]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group L] [TopologicalSpace L] [Group M] [TopologicalSpace M]
      {E : RationalRealization F G} {e : G ≃ₜ* H}
      {A : ParabolicModel H M} {B : ParabolicModel G L} (D : Position E e A B)
      (Y : FinRep.{g,r} M) (τ : FinRep.{g,r} L) {w : A.Lift} {w' : B.Lift}
      (T : ParabolicModel.Operator Y.obj.representation w)
      (U : ParabolicModel.Operator τ.obj.representation w')
      (h : RationalAubertOppositeInductionStatement.{g,r}),
      (space B τ).IsAdmissible →
      ((space B τ).HasFiniteLength → Function.Bijective U.selfMap) →
      D.FlatTest Y τ T U h → D.Analytic Y τ T U h)

end Langlands.Endoscopy.CoTempered
