import Langlands.Ngo.Nonstandard.StableGeometricCaps
import Langlands.Ngo.Nonstandard.ShiftedCapLift

/-! # Pointed cap actions with the dimension shift on each strict local scheme -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj DirectSum TensorProduct ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {U B Y : Scheme.{u}}

variable {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
variable {H A C : Db ℓ X} {h : HasMiddleCut ℓ X 0}
    {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B} {j : U ⟶ X}

/-- The geometric data at the generic point of a support of dimension `z`.
The shift is common to all the simple retracts tested at this point. -/
def HasShiftedCapFiber (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (c : H ⊗ A ⟶ A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)) (d : ℕ)
    (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (r : X ⟶ B) (x : X) (z : ℕ) : Prop :=
  HasNeutralCapRanks ω d p Δ r x ∧ HasShiftedCapChart h C x (-(z : ℤ)) ∧
    ∃ (V : Type (u+1)) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V)
      (q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V),
      IsRadicalProjection ω x q ∧ HasCapProductModel c x q

/-- Use the shifted boundary condition to lift the restricted action. The weighted
comparisons still take place in the original perverse coordinates. -/
theorem HasWeightedGenericColumns.shiftedPointed {K : Type u} [Field K]
    {c : H ⊗ A ⟶ A} {e : Retract C A}
    {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)}
    (data : HasWeightedGenericColumns h c e ω j) (inv : DeltaExtensionInvariant Y Δ)
    (hω : IsAlternatingCoefficientPairing ℓ X _ ω)
    (fibers : ∀ i : meetingSupports h C j, ∀ x, IsGenericPoint x i.val → x ∈ Set.range j.base →
      ∀ z : ℕ, topologicalKrullDim i.val = (z : ℕ∞) → HasShiftedCapFiber h C c ω d p Δ r x z)
    (strict : StrictLocalCapStatement.{u}) (prod : StalkProductActionStatement.{u})
    (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] [QuasiCompact π]
    (degrees : SplitPerverseDegrees ℓ h A) (he : H ◁ (e.r ≫ e.i) ≫ c = c ≫ (e.r ≫ e.i)) :
    HasPointedCaps.{u,u,u} h C d p Δ r j := by
  intro x z δ par gen F s sums
  have atPt (i) := fibers i (x i) (gen i) (par i).1.2 (z i) (par i).2.1
  choose V add mod q hq model using fun i => (atPt i).2.2
  have coord (i) := (atPt i).1.coordinates π hne inv hω (par i).2.2.1 (hq i)
  let fin := fun i => (coord i).1
  have len := finiteLength K hK ℓ hne X π
  choose actA actC hs using fun i =>
    (model i).shifted (atPt i).2.1 strict prod len degrees e he sums
  let towerA := fun i => (hs i).1
  let towerC := fun i => (hs i).2.1
  let inc := fun i => (hs i).2.2.2.1
  let genA := fun i => (hs i).2.2.2.2.1
  refine ⟨V, add, mod, fin, actC, towerC, fun i => (hs i).2.2.1,
    fun i => (coord i).2.1, fun i => (hs i).2.2.2.2.2, ?_⟩
  have models (i t : meetingSupports h C j) (hit : i < t) :=
    data i t hit (x i) (x t) (gen i) (gen t) (z t) (par t).2.1
      (F (ambientSupport t)) (s (ambientSupport t)) (sums (ambientSupport t))
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  have wt (a b) (sum : PerverseSum ℓ C P a b) (i t : meetingSupports h C j) (hit : i < t)
      (l : stalkTotal ℓ C (x t) ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P (x t) (-k))
      (hl : StalkRowCoordinates ℓ C P a b (x t) l) :
      HasWeightedAffineModel e (s (ambientSupport t)) l (z t) (q t) (derivedCap c (x t)) := by
    obtain ⟨W, _, _, w, hw, model⟩ := (models i t hit).2 a b sum l hl
    exact model.changeProjection hω hw (hq t)
  refine PointedCapTransport.of_germs hK hne π degrees e gen sums V q
    (fun i => derivedCap c (x i)) (fun i => (coord i).2.2.polarized hω)
    (fun i => derivedCap.germs c (x i)) genA inc wt ?_
  intro _ E R a b sum l hl rowActions rowTowers blocks lower i t hit
  exact (models i t hit).1.localCaps hω (coord i).2.2 (coord t).2.2 strict (hl i) (hl t)
    (genA i) (genA t) (inc i) (inc t)
    (blocks i (ambientSupport t)) (blocks t (ambientSupport t))
    (wt a b sum i t hit (l t) (hl t)).kills

end Langlands.Ngo.Nonstandard
