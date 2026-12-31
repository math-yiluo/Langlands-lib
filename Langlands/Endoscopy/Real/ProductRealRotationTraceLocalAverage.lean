import Langlands.Endoscopy.Real.ProductRealRotationTraceLocalTests
import Langlands.Endoscopy.Real.ProductRealRotationTraceAverage

/-! # Recovering a lift from an ordinary trace average at one supported test -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {X : F.OrientedClasses.{u,v,w} μ φ} {U V : UnitaryLift α X.out.val}
  {S : Set R.zeroGroup} {c : R.zeroGroup → ℂ}

/-- Tests supported in the region and pairing to one with the prescribed scalar. -/
def unitPairingTests (μ : Measure R.zeroGroup) (S : Set R.zeroGroup) (c : R.zeroGroup → ℂ) :
    Set (TestFunction R 1) := {k ∈ sliceTests S | slicePairing μ c k = 1}

theorem unitPairingTests_nonempty [IsLocallyFiniteMeasure μ] (hR : R.IsInnerType)
    (hS : IsOpen S) (hc : ContinuousOn c S) (hn : ¬ c =ᵐ[μ.restrict S] 0) :
    (unitPairingTests μ S c).Nonempty := by
  obtain ⟨k,hk,hne⟩ := exists_sliceTest_ne_zero hR hS hc hn
  let r := (slicePairing μ c k)⁻¹
  refine ⟨r • k,?_,?_⟩
  · apply Set.Subset.trans (closure_mono ?_) hk
    intro g hg he
    apply hg
    change r * k.val g = 0
    exact mul_eq_zero_of_right _ he
  · change (∫ g : R.zeroGroup, r * k.val g * c g ∂μ) = 1
    simp_rw [mul_assoc,integral_const_mul]
    exact inv_mul_cancel₀ hne

variable [μ.IsHaarMeasure] (ha : Continuous (α (-1) : G → G))
  (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)

/-- With the first test fixed, require a density on all tests and prescribe the
average only for second tests supported in the given region. -/
def MatchesLocalAverage (ha : Continuous (α (-1) : G → G))
    (X : F.OrientedClasses.{u,v,w} μ φ) (x : X.out.val.Space) (S : Set R.zeroGroup)
    (c : R.zeroGroup → ℂ) (k : TestFunction R 1) : Prop :=
  HasSliceDensity μ (traceAverage ha X x k) ∧
    ∀ f ∈ sliceTests S, traceAverage ha X x k f = slicePairing μ c f

include hc ht in
theorem HasTraceRestriction.matchesLocalAverage (hS : IsOpen S) (h : HasTraceRestriction X U S c)
    {x : X.out.val.Space} (hx : x ≠ 0) {k : TestFunction R 1} (hk : k ∈ unitPairingTests μ S c) :
    MatchesLocalAverage ha X x S c k := by
  have he : traceAverage ha X x k = orientedTrace X U (-1) := by
    rw [traceAverage_eq ha X U hc ht hx]
    funext f
    rw [traceProduct,h.on_sliceTests hS hk.1,hk.2,one_mul]
  rw [MatchesLocalAverage,he]
  exact ⟨h.density,fun _ hf => h.on_sliceTests hS hf⟩

include hc ht in
theorem matchesLocalAverage_iff (V : UnitaryLift α X.out.val) (hS : IsOpen S)
    (hcont : ContinuousOn c S) {x : X.out.val.Space} (hx : x ≠ 0)
    {k : TestFunction R 1} (hk : k ∈ unitPairingTests μ S c) :
    MatchesLocalAverage ha X x S c k ↔ ∃! U : UnitaryLift α X.out.val,
      HasTraceRestriction X U S c := by
  constructor
  · intro h
    have hkk := (h.2 k hk.1).trans hk.2
    have hex : ∃! U : UnitaryLift α X.out.val, ∀ f,
        orientedTrace X U (-1) f = traceAverage ha X x k f := by
      apply (existsUnique_traceAverage_iff ha X V hc ht hx _).mpr
      intro f g
      rw [traceAverage_eq ha X V hc ht hx] at hkk ⊢
      unfold traceProduct at *
      rw [mul_mul_mul_comm,hkk,one_mul]
    obtain ⟨U,hU,_⟩ := hex
    have hU' : HasTraceRestriction X U S c := by
      have := R.locallyCompactSpace_zeroGroup
      rw [hasTraceRestriction_iff_sliceTests (connectedRealPointsInnerType A G R hc) hS hcont,
        show orientedTrace X U (-1) = traceAverage ha X x k from funext hU]
      exact h
    refine ⟨U,hU',fun W hW => ?_⟩
    apply orientedTrace_injective X hc ht
    change orientedTrace X W (-1) = orientedTrace X U (-1)
    funext f
    rw [hU f,traceAverage_eq ha X W hc ht hx,traceProduct,hW.on_sliceTests hS hk.1,hk.2,one_mul]
  · rintro ⟨U,h,_⟩
    exact h.matchesLocalAverage ha hc ht hS hx hk

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
