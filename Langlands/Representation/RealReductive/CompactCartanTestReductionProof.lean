import Langlands.Representation.RealReductive.CartanTestCompletion
import Langlands.Representation.RealReductive.CartanTestOrbitLimit

/-! # The passage from compact tests to Schwartz invariant integrals -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup Filter Set
open scoped ENNReal NNReal
universe u v

private theorem length_eq_zero_of_elliptic {A : Type u} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} (hR : R.IsConnectedRealPoints)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsEllipticCartan h) (g : R.cartanSubgroup h) :
    R.cartanLength ((g : R.zeroGroup) : G) = 0 := by
  have hg : (g : R.zeroGroup) ∈ R.cartanCompactPart h :=
    (cartanSubgroup_eq_cartanCompactPart_of_isEllipticCartan
      (connectedRealPointsInnerType A G R hR) hh).le g.2
  let k : R.maximalCompact := ⟨((g : R.zeroGroup) : G), hg.2⟩
  simpa [k] using R.cartanLength_cartanMap k 0

set_option maxHeartbeats 800000 in
/-- The compact-test reduction for invariant integrals on elliptic Cartans. -/
theorem compactCartanTestReduction : CompactCartanTestReductionStatement.{u,v} := by
  intro hw ha hb he A _ _ _ _ _ G _ _ _ R hR h hh P hP d μ _ μH _ _ ν hν
  let L (f : schwartzSubmodule d) := R.invariantIntegral h P ν f.val
  have horb := invariantIntegral_regular_limit hR hh d μ μH ν hν (hw A G R) hP
  have hsub (f g : schwartzSubmodule d) : EqOn (L f - L g) (L (f - g)) (R.rhoCoverRegularSet h P) :=
    fun x hx => (horb x hx).1 f g
  have hest := hb A G R hR h hh P hP d μ μH ν hν
  have hext (f : schwartzSubmodule d) (hc : HasCompactSupport f.val) :
      ∃ E, R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) E ∧
        EqOn E (L f) (R.rhoCoverRegularSet h P) := by
    obtain ⟨E,hs,heq⟩ := he A G R hR h hh P hP d μ μH ν hν f hc
    exact ⟨E,hs,fun x hx => heq x hx⟩
  choose a hc ht using ha A G R hR d
  have hall (f : schwartzSubmodule d) :=
    extend_test_bounds hR hh.1 hP L hsub hext hest f (a f) (hc f) (ht f)
      (fun x hx => (horb x hx).2 f (a f) (ht f))
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨E,hs,heq⟩ := (hall ⟨f,hf⟩).1
    exact ⟨E,fun x hx => hs x (rhoCoverRegularSet_subset_noncompact hx),fun _ hx => heq hx⟩
  · intro w r _
    obtain ⟨C,n,i,hi⟩ := hest w
    refine ⟨C,n,fun k => (i k).1,fun k => (i k).2.1,fun k => (i k).2.2.val,?_⟩
    intro f hf E _ heq
    let F : schwartzSubmodule d := ⟨f,hf⟩
    have he' : EqOn E (L F) (R.rhoCoverRegularSet h P) := fun x hx => heq x hx
    refine iSup_le fun x => iSup_le fun hx => ?_
    rw [length_eq_zero_of_elliptic hR hh x.val.1, add_zero, Real.one_rpow, one_mul,
      rhoCoverWord_congr hR hh.1 hP isOpen_rhoCoverRegularSet he' w hx]
    refine (ENNReal.ofReal_le_ofReal ((hall F).2 w C i hi x hx)).trans ?_
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => apply_nonneg (schwartzSeminormFamily d (i k)) F)]
    refine mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _
    exact ENNReal.ofReal_toReal_le
  · intro f hf
    obtain ⟨E,hs,heq⟩ := (hall ⟨f,hf⟩).1
    exact ⟨E,hs,fun _ hx => heq hx⟩

end Langlands.RealReductive
