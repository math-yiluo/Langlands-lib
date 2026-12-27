import Langlands.Endoscopy.CoTempered.OrderedTwists
import Langlands.Endoscopy.CoTempered.OrderedOppositeFlat
import Langlands.Representation.Twist.AlgebraProof

/-! # Testing both opposite operators over the unramified character group -/

noncomputable section
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Filter Topology
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining OrderedOppositeFlat OrderedTwists
universe g r

namespace OrderedTorus

variable {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {M : Subgroup G} (Q : LeviParabolic M) (K : OpenSubgroup G)
    {V W : Type (max (g+1) r)} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}

/-- A family with the specified value on the compact subgroup and weakly
continuous restrictions on flat inputs at the base point. -/
def Test {Λ : Type g} [TopologicalSpace Λ] (t : Λ)
    (α : Λ → Representation ℂ M V) (β : Λ → Representation ℂ M W)
    (a : X.representation.Equiv (Q.toParabolic.ind (α t)))
    (b : Y.representation.Equiv (Q.toParabolic.ind (β t))) (f : X ⟶ Y) : Prop :=
  ∃ T : ∀ χ, (Q.toParabolic.ind (α χ)).IntertwiningMap (Q.toParabolic.ind (β χ)),
    (∀ (x : X) (k : K), Q.toParabolic.eval (β t) (T t (a x)) k.val =
      Q.toParabolic.eval (β t) (b (SmoothRep.hom f x)) k.val) ∧
    ∀ s, Q.Flat K.toSubgroup α s → ∀ k : K, ∀ φ : Module.Dual ℂ W,
      ContinuousAt (fun χ => φ (Q.toParabolic.eval (β χ) (T χ (s χ)) k.val)) t

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : RationalRealization F G} (P : E.OppositeParabolicData)

abbrev family (A : SmoothRep.{0,g,max (g+1) r} ℂ P.M) (χ : Params P) :=
  twist (character P χ) A.representation

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem unit (A : SmoothRep.{0,g,max (g+1) r} ℂ P.M) : A.representation = family P A 1 := by
  have h : character P 1 = 1 := by ext; rfl
  rw [family, h, twist_one]

/-- The target twist can depend on the source parameter, for example by
transport through a Weyl action. Both operators use the same two families. -/
def Tests (A B : SmoothRep.{0,g,max (g+1) r} ℂ P.M)
    (a : X.representation.Equiv ((opposite P).toParabolic.ind A.representation))
    (b : Y.representation.Equiv ((opposite P).toParabolic.ind B.representation))
    (f k : X ⟶ Y) : Prop :=
  ∃ (U : OpenSubgroup G) (w : Params P → Params P) (hw : w 1 = 1),
    let α := family P A
    let β := family P B ∘ w
    let ha : A.representation = α 1 := unit P A
    let hb : B.representation = β 1 := (unit P B).trans (congrArg (family P B) hw.symm)
    IsCompact (U : Set G) ∧ Covers (opposite P) U ∧
      Test (opposite P) U 1 α β (X := X) (Y := Y) (ha ▸ a) (hb ▸ b) f ∧
      Test (opposite P) U 1 α β (X := X) (Y := Y) (ha ▸ a) (hb ▸ b) k

end OrderedTorus

/-- Reduction of the flat comparison to the two families over the torus. -/
def OrderedTorusStatement : Prop :=
  OrderedTwistsStatement.{g,r} → OrderedOppositeFlatStatement.{g,r} →
  ∀ {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {E : RationalRealization F G} (P : E.OppositeParabolicData)
    (A B : SmoothRep.{0,g,max (g+1) r} ℂ P.M)
    {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}
    (a : X.representation.Equiv ((opposite P).toParabolic.ind A.representation))
    (b : Y.representation.Equiv ((opposite P).toParabolic.ind B.representation))
    (f k : X ⟶ Y), A.IsIrreducible → A.IsAdmissible →
    OrderedTorus.Tests P A B a b f k → Along (opposite P) a b f k

end Langlands.Endoscopy.CoTempered
