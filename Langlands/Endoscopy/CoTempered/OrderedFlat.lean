import Langlands.Endoscopy.CoTempered.OrderedCompact
import Langlands.Endoscopy.GenericIntertwining.FlatPicture

/-! # Deformation from pointwise tests on flat sections -/

noncomputable section
open CategoryTheory Filter Topology
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
universe g r

namespace OrderedFlat
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}
    {K : OpenSubgroup G} {V W : Type (max (g+1) r)} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

/-- A line of inducing representations with the specified zero fiber. -/
structure Line (K : OpenSubgroup G) (X : SmoothRep.{0,g,max (g+1) r} ℂ G)
    (V : Type (max (g+1) r)) [AddCommGroup V] [Module ℂ V] where
  M : Subgroup G
  P : LeviParabolic M
  π : ℂ → Representation ℂ M V
  picture : P.FlatPicture K.toSubgroup π
  origin : X.representation.Equiv (P.toParabolic.ind (π 0))

abbrev Line.ind (D : Line K X V) (z : ℂ) := D.P.toParabolic.ind (D.π z)

/-- Evaluate on flat sections using only the values on the common open subgroup. -/
def OnSections (D : Line K X V) (E : Line K Y W) (f : X ⟶ Y) : Prop :=
  ∃ T : ∀ z, (D.ind z).IntertwiningMap (E.ind z),
    (∀ x : X, T 0 (D.origin x) = E.origin (SmoothRep.hom f x)) ∧
    ∀ s, D.P.Flat K.toSubgroup D.π s → ∀ k : K, ∀ φ : Module.Dual ℂ W,
      ContinuousAt (fun z => φ (E.P.toParabolic.eval (E.π z) (T z (s z)) k.val)) 0

end OrderedFlat

open OrderedFlat
/-- Apply the compact criterion to parabolic induction in flat coordinates.
The two lines may have different parabolics and inducing spaces. -/
def OrderedFlatStatement : Prop :=
  OrderedCompactStatement.{g,r} →
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}
    {K : OpenSubgroup G} {V W : Type (max (g+1) r)} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (D : Line K X V) (E : Line K Y W) (f k : X ⟶ Y),
    Y.IsAdmissible → Function.Bijective (SmoothRep.hom k) →
    (∃ᶠ z in 𝓝[≠] (0 : ℂ), (D.ind z).IsIrreducible) →
    OnSections D E f → OnSections D E k → OrderedCoefficients.Varies.{g,r} f k

end Langlands.Endoscopy.CoTempered
