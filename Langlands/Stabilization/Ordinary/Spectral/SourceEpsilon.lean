import Langlands.Stabilization.Ordinary.Spectral.SourceLeviProjection
import Langlands.Stabilization.Ordinary.Spectral.EpsilonHeightSupport
import Langlands.Stabilization.Local.TwistedMap

/-! # Realization and central cosets for the ordinary source epsilon map -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

open CategoryTheory Langlands.GroupScheme Langlands.Endoscopy Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Local.Schwartz Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Hecke
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  (hβ : M.α = Iso.refl M.G) {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]

section Transport

variable {a : Regular M.α → Y} {b : Regular X.α → W} {U : Set W} {V : Set (Regular M.α)}
  {I IE : Dist M.tests →ₗ[ℂ] Dist X.tests}
  {R : Parameters (leviChart (sourceChart M)) a}
  {θ : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q}
  {ε : tests00 X.tests b U →ₗ[ℂ] (sourceChart M).almost.Q}

/-- Use the same invariant and fibres, in valuation coordinates. -/
def ordinarySourceParameters (R : Parameters (leviChart (sourceChart M)) a) :
    Parameters (leviChart (ordinarySourceChart M hβ)) a where
  invariant := R.invariant
  continuous := R.continuous
  fibre := R.fibre
  height := ordinaryLogEquiv M.D.reductive hβ ∘ R.height
  loc := R.loc.comp _
  factor i := (ordinaryLogEquiv_height M.D.reductive hβ i.val).symm.trans
    (congrArg (ordinaryLogEquiv M.D.reductive hβ) (R.factor i))

theorem ordinarySource_realizes
    (hε : Realizes (leviChart (sourceChart M)) X.tests a b U V I IE R θ ε) :
    Realizes (leviChart (ordinarySourceChart M hβ)) X.tests a b U V I IE
      (ordinarySourceParameters hβ R) ((ordinaryClassEquiv hβ).toLinearMap.comp θ)
      ((ordinaryClassEquiv hβ).toLinearMap.comp ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f i hi
    exact (ordinaryClassEquiv_eval hβ i (ε f)).trans (hε.1 f i hi)
  · intro f x hx
    obtain ⟨y, rfl⟩ := (ordinaryClassEquiv hβ).surjective x
    exact congrArg (ordinaryClassEquiv hβ) (hε.2.1 f y fun i hi =>
      (ordinaryClassEquiv_eval hβ i y).symm.trans (hx i hi))
  · intro T hT f δ hδ
    let S := (ordinaryClassEquiv hβ).toLinearMap.dualMap.comp T
    have hS : R.IsEvaluation S := by
      intro y d hd
      apply LinearMap.ext
      intro x
      change T d (ordinaryClassEquiv hβ x) = d ((sourceChart M).component (R.height y) x)
      rw [hT y d hd]
      exact congrArg d (ordinaryClassEquiv_component hβ (R.height y) x)
    exact hε.2.2.1 S hS f δ hδ
  · obtain ⟨c, hc⟩ := hε.2.2.2.1
    refine ⟨c, fun f => ?_⟩
    change ordinaryClassEquiv hβ (ε f) =
      ordinaryClassEquiv hβ (θ f.val) + (ordinarySourceChart M hβ).ofCompact (c f)
    rw [hc, map_add]
    exact congrArg (ordinaryClassEquiv hβ (θ f.val) + ·) (ordinaryClassEquiv_ofCompact hβ (c f))
  · obtain ⟨g, hg⟩ := hε.2.2.2.2
    refine ⟨(ordinaryTestEquiv M.D.reductive hβ).toLinearMap.comp g, fun f => ?_⟩
    exact ⟨(ordinaryClassEquiv_classOf hβ (g f)).symm.trans
      (congrArg (ordinaryClassEquiv hβ) (hg f).1), (hg f).2⟩

end Transport

variable [CharZero F] {t : LocalTriplet X} {L : SourceLevi X M} (D : ComparisonInputs t L)
  (A : Twisted.Coordinates M Y) (B : Twisted.Coordinates X W)
  {θ : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q}
  (hε : Realizes (Twisted.chart M) X.tests A.index B.index (Twisted.exceptional t B.P.value)
    L.L.regular D.invariant.integral (D.E.integral D.stable) A.param θ (Twisted.epsilon D B))

/-- The source weighted defect of `Twisted.epsilon` on the ordinary valuation lattice. -/
def ordinarySourceEpsilon :
    Twisted.tests t B.P.value →ₗ[ℂ] (ordinarySourceChart M hβ).almost.Q :=
  (ordinaryClassEquiv hβ).toLinearMap.comp (Twisted.epsilon D B)

include hε in
theorem ordinarySourceEpsilon_realizes :
    Realizes (leviChart (ordinarySourceChart M hβ)) X.tests A.index B.index
      (Twisted.exceptional t B.P.value) L.L.regular D.invariant.integral (D.E.integral D.stable)
      (ordinarySourceParameters hβ A.param) ((ordinaryClassEquiv hβ).toLinearMap.comp θ)
      (ordinarySourceEpsilon hβ D B) :=
  ordinarySource_realizes hβ hε

variable {C : Subgroup (rationalPoints X.G)} (hc : C ≤ Subgroup.center (rationalPoints X.G))
  (hα : X.α = Iso.refl X.G) (p : L.L.regular)
  (hD : ∀ b : HeightImage X.α, IsCompact ((C : Set (rationalPoints X.G)) ∩
    (fun g => (twistedHeight X.α).linear (Additive.ofMul g)) ⁻¹' {b}))
  (hcut : ∀ i ∈ L.L.regular, ∀ g, (D.E.integral D.stable - D.invariant.integral) (M.tests.eval i)
      (X.tests.classOf ((twistedHeight X.α).compactCut
        (HeightChart.point ((twistedHeight X.α).height (L.L.chart.j i.val))) g)) =
    (D.E.integral D.stable - D.invariant.integral) (M.tests.eval i) (X.tests.classOf g))

include hc hα p hD hcut hε in
theorem sourceEpsilon_cosets (f : Twisted.tests t B.P.value) :
    let q := QuotientAddGroup.mk' (centralPeriods (twistedHeight M.α) (sourceLeviSubgroup L C))
    Twisted.epsilon D B f ∈ cosetClasses (sourceChart M) q ∧
      θ f.val ∈ cosetClasses (sourceChart M) q := by
  have h (i : Regular M.α) (hi : i ∈ L.L.regular) (g : SchwartzBruhat (rationalPoints X.G)) :
      (D.E.integral D.stable - D.invariant.integral) (M.tests.eval i)
        (X.tests.classOf ((twistedHeight X.α).compactCut
          (HeightChart.point (leviHeight L.L ((sourceChart M).ht i))) g)) =
      (D.E.integral D.stable - D.invariant.integral) (M.tests.eval i) (X.tests.classOf g) := by
    have he : leviHeight L.L ((sourceChart M).ht i) =
        (twistedHeight X.α).height (L.L.chart.j i.val) := leviHeight_point L.L i.val
    rw [he]
    exact hcut i hi g
  let P := sourceLeviProjection L hc hα p hD
  exact ⟨epsilon_coset_of_slice (sourceChart X) (sourceChart M) hε h P rfl f,
    theta_coset_of_slice (sourceChart X) (sourceChart M) hε h P rfl f⟩

include hc hα p hD hcut hε in
theorem ordinarySourceEpsilon_periodizable (ω : SmoothUnitaryCharacter (sourceLeviSubgroup L C))
    (temp : Set (M.tests.Q →ₗ[ℂ] ℂ)) (f : Twisted.tests t B.P.value) :
    let S := periodizableClasses (ordinarySourceChart M hβ) ω temp
    let χ := matchingForms (sourceChart M) (sourceLeviSubgroup L C) ω.toMonoidHom temp
    (ordinarySourceEpsilon hβ D B f ∈ S ↔ IsSchwartzClass (sourceChart M) χ (Twisted.epsilon D B f)) ∧
      (ordinaryClassEquiv hβ (θ f.val) ∈ S ↔
        IsSchwartzClass (sourceChart M) χ (Twisted.epsilon D B f)) := by
  obtain ⟨he, ht⟩ := sourceEpsilon_cosets D A B hε hc hα p hD hcut f
  refine ⟨(ordinaryClassEquiv_periodizable hβ ω temp _).trans (and_iff_right he),
    (ordinaryClassEquiv_periodizable hβ ω temp _).trans ((and_iff_right ht).trans ?_)⟩
  exact (epsilon_schwartz_iff_theta (sourceChart X) (sourceChart M) hε _ f).symm

end Langlands.Stabilization.Ordinary.Spectral
