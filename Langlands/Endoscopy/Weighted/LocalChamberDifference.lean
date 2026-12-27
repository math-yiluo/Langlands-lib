import Langlands.Endoscopy.Weighted.BasedFaceHeights
import Langlands.Endoscopy.Weighted.LocalFaceIntegral

/-! # Measurable height differences on the local Lie orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily
open GroupScheme Nonstandard InvariantCut GMFamily MeasureTheory MulAction
open StableOrbit QuotientIntegration ActionOrbital Plancherel
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped ValuativeRel RealInnerProductSpace RationalLie CategoryTheory.MonObj

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (x : RegularParameter π ρ S)

local notation "X" => U.family.data x
local notation "R" => InvariantCut.relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

theorem chamberHeight_levi (m : rationalPoints C.M) (g : rationalPoints C.G)
    (P : parabolics R A) :
    U.chamberHeight (C.chamberEquiv e) (rationalPoints.map C.i m * g) P.val =
      insidePoint e ρ S (LeviHeight.lift C.P C.L ρ e U.height (valuationHeight C.M m)) +
      U.chamberHeight (C.chamberEquiv e) g P.val := by
  rw [chamberHeight_apply, chamberHeight_apply, LocalParabolic.height_mul, map_add]
  rfl

/-- Height difference on a class orbit. The two chambers have the same left
Levi translation, which cancels before passing to the quotient. -/
def orbitDifference (c : (X).C) (P Q : parabolics R A) :
    LeftQuotient (stabilizer (X).G ((X).point c)) → A :=
  descend _ (fun g => U.chamberHeight (C.chamberEquiv e) g P.val -
    U.chamberHeight (C.chamberEquiv e) g Q.val) (by
      intro t g
      obtain ⟨m, hm⟩ := (U.orbit x).inside c t.property
      rw [← hm, U.chamberHeight_levi m g P, U.chamberHeight_levi m g Q,
        add_sub_add_left_eq_sub])

theorem orbitDifference_out (c : (X).C) (P Q : parabolics R A)
    (t : LeftQuotient (stabilizer (X).G ((X).point c))) :
    U.chamberHeight (C.chamberEquiv e) t.out P.val -
      U.chamberHeight (C.chamberEquiv e) t.out Q.val = U.orbitDifference x c P Q t :=
  congrArg (U.orbitDifference x c P Q) (Quotient.out_eq t)

theorem locallyConstant_orbitDifference (c : (X).C) (P Q : parabolics R A) :
    IsLocallyConstant (U.orbitDifference x c P Q) := by
  apply locallyConstant_of_open_right _ (K := C.B.integralPoints) C.B.isOpen_integralPoints_localField
  intro g k hk
  change U.chamberHeight (C.chamberEquiv e) (g * k) P.val -
    U.chamberHeight (C.chamberEquiv e) (g * k) Q.val =
    U.chamberHeight (C.chamberEquiv e) g P.val - U.chamberHeight (C.chamberEquiv e) g Q.val
  simp only [chamberHeight_apply, LocalParabolic.height_mul_of_mem_integralPoints _ g hk]

/-- The arbitrary choice of representatives in the local block does not affect
measurability of chamber differences. -/
theorem measurableDifferences_localBlock [MeasurableSpace V] [BorelSpace V]
    (χ : LeviClasses (U.y x) → ℂ) : (U.localBlock x χ).MeasurableDifferences R := by
  constructor
  · intro c
    have h : Measurable (orbitFunction (X).G ((X).point c) (unitTest (X).U)) :=
      measurable_unit_orbit _ _ C.B.isOpen_integralPoints_localField
        (fun _ => RationalLie.smul_mem_lattice C.B)
    exact (measurable_const (a := χ c)).mul ((measurable_const
      (a := (lieDiscriminantFactor F ((X).point c) : ℂ))).mul h)
  · intro c P Q
    have h : Measurable (U.orbitDifference x c P Q) :=
      (U.locallyConstant_orbitDifference x c P Q).continuous.measurable
    rw [← funext (U.orbitDifference_out x c P Q)] at h
    exact h

end Langlands.Endoscopy.Weighted.LocalLieFamily
