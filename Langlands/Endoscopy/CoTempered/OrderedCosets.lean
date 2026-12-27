import Langlands.Endoscopy.CoTempered.OrderedTorus
import Langlands.Representation.Induction.FixedVectorModel

/-! # Identity evaluations on single double cosets -/

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Filter Topology
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining OrderedOppositeFlat OrderedTwists OrderedTorus
universe g r

namespace OrderedCosets

variable {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {M : Subgroup G} (Q : LeviParabolic M)
    {V W : Type (max (g+1) r)} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}

abbrev action (π : Representation ℂ M V) : Representation ℂ Q.P V :=
  twist Q.toParabolic.half.toMonoidHom (π.comp Q.split.projection)

/-- Check the output at the identity on a section supported on `Q.P x H`
with the same value `v` at `x` for every parameter. -/
def AtOne {Λ : Type g} [TopologicalSpace Λ] (t : Λ)
    (α : Λ → Representation ℂ M V) (β : Λ → Representation ℂ M W)
    (a : X.representation.Equiv (Q.toParabolic.ind (α t)))
    (b : Y.representation.Equiv (Q.toParabolic.ind (β t))) (f : X ⟶ Y) : Prop :=
  ∃ T : ∀ χ, (Q.toParabolic.ind (α χ)).IntertwiningMap (Q.toParabolic.ind (β χ)),
    (∀ x : X, Q.toParabolic.eval (β t) (T t (a x)) 1 =
      Q.toParabolic.eval (β t) (b (SmoothRep.hom f x)) 1) ∧
    ∀ (H : OpenSubgroup G) (hH : IsCompact (H : Set G)) (x : G) (v : V)
      (hv : ∀ χ, v ∈ fixedVectors (action Q (α χ)) (Induction.conjOpenSubgroup Q.P H x).toSubgroup)
      (φ : Module.Dual ℂ W),
      ContinuousAt (fun χ => φ (Q.toParabolic.eval (β χ) (T χ
        (Induction.fixedDoubleCosetSection Q.P (action Q (α χ)) H hH x ⟨v, hv χ⟩).val) 1)) t

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : RationalRealization F G} (P : E.OppositeParabolicData)

def Pair (A B : SmoothRep.{0,g,max (g+1) r} ℂ P.M)
    (a : X.representation.Equiv ((opposite P).toParabolic.ind A.representation))
    (b : Y.representation.Equiv ((opposite P).toParabolic.ind B.representation))
    (f k : X ⟶ Y) : Prop :=
  ∃ (w : Params P → Params P) (hw : w 1 = 1),
    let α := family P A
    let β := family P B ∘ w
    let ha : A.representation = α 1 := OrderedTorus.unit P A
    let hb : B.representation = β 1 := (OrderedTorus.unit P B).trans (congrArg (family P B) hw.symm)
    AtOne (opposite P) 1 α β (X := X) (Y := Y) (ha ▸ a) (hb ▸ b) f ∧
    AtOne (opposite P) 1 α β (X := X) (Y := Y) (ha ▸ a) (hb ▸ b) k

end OrderedCosets

/-- A common compact subgroup and the two full flat-input tests follow
from the two single-coset calculations at the identity. -/
def OrderedCosetsStatement : Prop :=
  ∀ {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {E : RationalRealization F G} (P : E.OppositeParabolicData)
    (A B : SmoothRep.{0,g,max (g+1) r} ℂ P.M)
    {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}
    (a : X.representation.Equiv ((opposite P).toParabolic.ind A.representation))
    (b : Y.representation.Equiv ((opposite P).toParabolic.ind B.representation))
    (f k : X ⟶ Y), OrderedCosets.Pair P A B a b f k → OrderedTorus.Tests P A B a b f k

end Langlands.Endoscopy.CoTempered
