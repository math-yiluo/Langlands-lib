import Langlands.Endoscopy.CoTempered.FlagSingle
import Langlands.Endoscopy.CoTempered.MaximalRegularityProof

/-! # The unitary point of the outer flag series -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MaximalReflection
universe g v
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Series
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K)

/-- Recover the direction of an exponential line using its character at one. -/
def logDirection (m : A.D.M) : ℝ := Real.log ‖((A.χ 1).val m : ℂ)‖

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem continuous_logDirection : Continuous A.logDirection := by
  apply Continuous.log (Units.continuous_val.comp (A.χ 1).val.continuous).norm
  exact fun m => norm_ne_zero_iff.mpr ((A.χ 1).val m).ne_zero

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem logDirection_mul (m n : A.D.M) : A.logDirection (m*n) = A.logDirection m + A.logDirection n := by
  unfold logDirection
  rw [map_mul, Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ((A.χ 1).val m).ne_zero)
    (norm_ne_zero_iff.mpr ((A.χ 1).val n).ne_zero)]

omit [LocallyCompactSpace G] in
theorem exponential_line (h : ∀ m : A.D.M, ∃ r : ℝ, ∀ s : ℂ,
    ((A.χ s).val m : ℂ) = Complex.exp (s * r)) : IsLine A.family A.logDirection := by
  intro s m
  obtain ⟨r,hr⟩ := h m
  have he : A.logDirection m = r := by
    rw [logDirection, hr, one_mul, Complex.norm_exp, Complex.ofReal_re, Real.log_exp]
  change ((A.χ s).val m : ℂ) • A.A.representation m =
    Complex.exp (s * A.logDirection m) • (((A.χ 0).val m : ℂ) • A.A.representation m)
  rw [he, hr, hr, zero_mul, Complex.exp_zero, one_smul]

theorem admissible_point (h : A.A.IsAdmissible) (s : ℂ) : IsAdmissible (A.D.ind (A.family s)) := by
  let : CompactSpace (Induction.LeftQuotient A.D.P) := by
    apply Induction.compactSpace_leftQuotient_of_compact_representatives A.D.P A.compact
    intro g
    obtain ⟨u,t,hu⟩ := A.iwasawa g
    exact ⟨u,u.property,t,t.property,hu⟩
  exact Aubert.General.normalizedInductionFunctor_obj_isAdmissible A.D.split A.D.closed
    A.projection (A.twisted s) ((SmoothRep.isAdmissible_twist_iff _ _ A.A).mpr h)

theorem admissible_reflection (w : Lift A.D A.D) (h : A.A.IsAdmissible) (s : ℂ) :
    IsAdmissible (A.D.ind (w.act (A.family s))) :=
  (A.translate w).admissible_point
    (isAdmissible_comp_continuousMulEquiv A.A.representation w.levi.symm h) s

end Series
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
universe u v
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {b : ℕ+} {k N : ℕ} {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] {e : Fin k → ℝ}

namespace Wing
variable (W : Wing B e) (D : Frame B)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] (hG : IsConnectedReductive G)

attribute [local instance] Wing.affine
variable (δ : rationalCharacters W.M) (π : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
  (C : FlagCompact G)

local notation "X₀" => node W hG δ π
local notation "I₀" => series W hG δ π C

open MaximalReflection
omit [Mono ρ.hom.hom] in
theorem direction : IsLine (I₀).family (I₀).logDirection := by
  apply Series.exponential_line
  intro m
  refine ⟨-((rationalCharacterValuation W.M
    ((parabolicLeviPointHomeomorph (presentation W hG)).symm m)).toAdd δ : ℝ) *
    Real.log (LocalField.residueCardinality F), fun s => ?_⟩
  rw [twist, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast, ← mul_assoc, mul_neg]

theorem admissible_pair (ha : π.IsAdmissible) (s : ℂ) :
    IsAdmissible ((I₀).D.ind ((I₀).family s)) ∧
    IsAdmissible ((I₀).D.ind ((lift W D hG δ π C).act ((I₀).family s))) :=
  ⟨(I₀).admissible_point (node_admissible W hG δ π ha) s,
    (I₀).admissible_reflection _ (node_admissible W hG δ π ha) s⟩

end Wing
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
