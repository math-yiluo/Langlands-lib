import Langlands.Ngo.Nonstandard.LiePicard
import Langlands.Ngo.Nonstandard.PicardPowers
import Langlands.Ngo.Counting.ComponentOpen

/-! # Descent of the stable Lie integral comparison from large extension degrees -/

noncomputable section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard.ReductiveLieOrbit.PicardData

open Counting
universe z

attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ actionM PicardPowers.groupC

variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {J : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine J.X.left]
  [LocallyOfFiniteType J.X.hom] {d : ReductiveLieOrbit J} {𝓙 : IntegralModel ↥𝒪[k] k J.toGrp}
  (P : PicardData d 𝓙)

/-- Keep the quotient group instance used by the Picard action. -/
local instance picardCommGroup : CommGroup (PicardPoints 𝓙 P.Ω) where
  toGroup := inferInstance
  mul_comm := mul_comm

/-- Extension degree data for the same Picard action used in the local Lie mass.
The fixed-field condition concerns the valued coefficient extension. -/
structure Extensions where
  powers : PicardPowers.{_,_,z} (P := PicardPoints 𝓙 P.Ω) (M := P.M) (picardAut 𝓙 P.Ω P.ρ P.hρ) P.τ P.compatM
  fixedField : ∀ z, P.ρ z = z → z ∈ Set.range (algebraMap k P.Ω)

namespace Extensions

variable {P} (A : P.Extensions)

local notation "R" => rationalPoints J.toGrp
local instance : TopologicalSpace R := rationalPointTopology k J.X
local instance : MeasurableSpace R := borel _
local instance : BorelSpace R := ⟨rfl⟩
local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup k J.toGrp

/-- The subgroup over the neutral component in this presentation. -/
def neutral : OpenSubgroup R :=
  componentOpen 𝓙 P.Ω (C := A.powers.C) A.powers.q

theorem neutral_compact : IsCompact (A.neutral : Set R) := by
  have := A.powers.fixed_one
  exact componentOpen_compact 𝓙 P.Ω P.ρ P.hρ (C := A.powers.C) A.powers.q A.fixedField P.langJ

variable (dt : pointMeasure J) [dt.IsHaarMeasure]

/-- In degree one the component factor changes the integral volume to the
volume of the inverse image of the neutral component. -/
theorem mass_one : A.powers.mass 1 Nat.one_pos =
    (dt.real (A.neutral : Set R) : ℂ) * d.orbital dt := by
  have := A.powers.fixed_one
  have hvol := componentOpen_volume 𝓙 P.Ω P.ρ P.hρ (C := A.powers.C) A.powers.q A.fixedField P.langJ dt
  rw [A.powers.mass_one P.finite]
  change (Nat.card (FixedKernel A.powers.q (picardAut 𝓙 P.Ω P.ρ P.hρ)) : ℂ) * P.count = _
  rw [P.count_eq dt, ← mul_assoc]
  have hc := congrArg Complex.ofReal hvol
  rw [Complex.ofReal_mul, Complex.ofReal_natCast] at hc
  exact congrArg (fun z : ℂ => z * d.orbital dt) hc

variable {J' : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine J'.X.left]
  [LocallyOfFiniteType J'.X.hom] {d' : ReductiveLieOrbit J'} {𝓙' : IntegralModel ↥𝒪[k] k J'.toGrp}
  {Q : PicardData d' 𝓙'} (B : Q.Extensions)

local notation "S" => rationalPoints J'.toGrp
local instance : TopologicalSpace S := rationalPointTopology k J'.X
local instance : MeasurableSpace S := borel _
local instance : BorelSpace S := ⟨rfl⟩
local instance : IsTopologicalGroup S := rationalPoint_isTopologicalGroup k J'.toGrp

variable (du : pointMeasure J') [du.IsHaarMeasure]
  (hvol : dt (A.neutral : Set (rationalPoints J.toGrp)) = du (B.neutral : Set (rationalPoints J'.toGrp)))

include hvol in
/-- Once the two larger subgroups have equal volume, equality of the degree-one
products is exactly the stable Lie orbital identity. -/
theorem mass_one_eq_iff : A.powers.mass 1 Nat.one_pos = B.powers.mass 1 Nat.one_pos ↔
    d.orbital dt = d'.orbital du := by
  have hv : dt.real (A.neutral : Set R) = du.real (B.neutral : Set S) := congrArg ENNReal.toReal hvol
  have hp : 0 < dt.real (A.neutral : Set R) :=
    ENNReal.toReal_pos (A.neutral.isOpen.measure_pos dt ⟨1, A.neutral.one_mem⟩).ne'
      (show dt (A.neutral : Set R) < ⊤ from A.neutral_compact.measure_lt_top).ne
  rw [A.mass_one dt, B.mass_one du, ← hv, mul_right_inj' (Complex.ofReal_ne_zero.mpr hp.ne')]

variable (p : J ⟶ J') (hm : MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom p)) dt du)

include hvol hm in
/-- Equivalence with the index relation for the original integral models. -/
theorem mass_one_eq_iff_balanced : A.powers.mass 1 Nat.one_pos = B.powers.mass 1 Nat.one_pos ↔
    BalancedPicardCount 𝓙 𝓙' p P.count Q.count :=
  (A.mass_one_eq_iff dt B du hvol).trans (P.balanced_iff dt Q du p hm).symm

include hvol hm in
/-- Uniform trace formulas and equality in all sufficiently large degrees give
the original balanced Picard count comparison. -/
theorem balanced_of_tail {K : Type*} [Field K] (e : K →+* ℂ)
    (hA : A.powers.HasTraces e) (hB : B.powers.HasTraces e) (N : ℕ)
    (ht : ∀ n (hn : 0 < n), N ≤ n → A.powers.mass n hn = B.powers.mass n hn) :
    BalancedPicardCount 𝓙 𝓙' p P.count Q.count :=
  (A.mass_one_eq_iff_balanced dt B du hvol p hm).mp
    (A.powers.mass_eq_of_tail e B.powers hA hB N ht 1 Nat.one_pos)

end Extensions
end Langlands.Ngo.Nonstandard.ReductiveLieOrbit.PicardData
