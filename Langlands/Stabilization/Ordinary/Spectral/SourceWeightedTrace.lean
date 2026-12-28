import Langlands.Stabilization.Ordinary.Spectral.SourceEpsilon
import Langlands.Stabilization.Ordinary.Spectral.SourceTraceDecay

/-! # Unitary trace estimates for the ordinary source weighted defect -/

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
open Filter MeasureTheory Langlands.BaseChange Langlands.Endoscopy.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

universe y

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  (hα : X.α = Iso.refl X.G) (hβ : M.α = Iso.refl M.G)
  {C : Subgroup (rationalPoints X.G)} (hc : C ≤ Subgroup.center (rationalPoints X.G))
  (hmX : ∀ c : C, CentralTranslation.Measures X (sourceCenter X (Subgroup.inclusion hc c)))

include hα hmX in
theorem sourceChart_translation :
    letI := sourceSmul X hc
    OrbitalTranslation (sourceChart X) C := by
  let _ := sourceSmul X hc
  refine ⟨?_, (ordinarySource_translation hα hc hmX).value⟩
  intro c i
  let D := twistedHeight X.α
  change D.height (c.val * i.val) = D.height i.val + D.linear (Additive.ofMul c.val)
  rw [HeightChart.height, HeightChart.height, ofMul_mul, map_add, add_comm (D.linear _),
    add_assoc]

variable [CharZero F] {t : LocalTriplet X} {L : SourceLevi X M} (D : ComparisonInputs t L)
  (χ : SmoothUnitaryCharacter C) {S : Set (Regular X.α)}
  (hS : let _ := sourceSmul X hc; ∀ j, ∃ (c : C) (k : Regular X.α), k ∈ S ∧ c • k = j)

/-- Evaluate the endoscopic minus invariant row at the ambient height of
its Levi argument, on a class of tests compact modulo `C`. -/
def sourceWeightedDefect : (centralCompactTests (sourceChart X) C χ.toMonoidHom S).Q →ₗ[ℂ]
    (Regular M.α → ℂ) := by
  let _ := sourceSmul X hc
  exact centralWeightedDefect (sourceChart X) (ordinarySourceChart M hβ)
    (sourceChart_translation hα hc hmX) χ hS (fun i => (twistedHeight X.α).height (L.L.chart.j i.val))
    D.invariant.integral (D.E.integral D.stable)

variable [C.Normal] [MeasurableSpace C] [BorelSpace C] (dc : Measure C) [dc.IsHaarMeasure]
  (hC : IsClosed (C : Set (rationalPoints X.G)))
  (hD : ∀ b : HeightImage X.α, IsCompact ((C : Set (rationalPoints X.G)) ∩
    (fun g => (twistedHeight X.α).linear (Additive.ofMul g)) ⁻¹' {b}))
  (p : L.L.regular)
  (hm : ∀ z : sourceLeviSubgroup L C, CentralTranslation.Measures M
    (sourceCenter M (Subgroup.inclusion (sourceLeviSubgroup_center L hc) z)))
  (ω : SmoothUnitaryCharacter (sourceLeviSubgroup L C))
  (dz : Measure (sourceLeviSubgroup L C)) [dz.IsHaarMeasure]
  (ht : MeasurePreserving (sourceLeviCenterEquiv L hc hα p).symm dc dz)
  (hχ : ∀ c : C, χ c = ω ((sourceLeviCenterEquiv L hc hα p).symm c))
  {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
  (A : Twisted.Coordinates M Y) (B : Twisted.Coordinates X W)
  {θ : X.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q}
  (hε : Realizes (Twisted.chart M) X.tests A.index B.index (Twisted.exceptional t B.P.value)
    L.L.regular D.invariant.integral (D.E.integral D.stable) A.param θ (Twisted.epsilon D B))
  (hrow : let _ := sourceSmul M (sourceLeviSubgroup_center L hc)
          ∀ i : Regular M.α, i ∈ L.L.regular →
          IsWeightedSlice (sourceChart X) (sourceLeviCenterEquiv L hc hα p).symm
            ((twistedHeight X.α).height (L.L.chart.j i.val))
            (fun j : Regular M.α => (D.E.integral D.stable - D.invariant.integral) (M.tests.eval j)) i)
  (temp : Set (M.tests.Q →ₗ[ℂ] ℂ))
  (hsch : ∀ f : Twisted.tests t B.P.value, IsSchwartzClass (sourceChart M)
    (matchingForms (sourceChart M) (sourceLeviSubgroup L C) ω.toMonoidHom temp) (Twisted.epsilon D B f))
  {W' : Type*} [TopologicalSpace W'] {q' : S → W'} {X' : Set W'} {r : Regular X.α → S}
  (hr : let _ := sourceSmul X hc; ∀ j, ∃ c : C, c • (r j).val = j)
  (hrq : ∀ y ∈ Twisted.exceptional t B.P.value, ∃ y' ∈ X',
    Tendsto r (classFilter B.index y) (classFilter q' y'))

include hC hD hm ht hχ hε hrow hsch hr hrq in
theorem existsUnique_sourceWeightedDefect :
    ∃! e : tests00 (centralCompactTests (sourceChart X) C χ.toMonoidHom S) q' X' →ₗ[ℂ]
        (centralTests (ordinarySourceChart M hβ) (sourceLeviSubgroup L C) ω.toMonoidHom).Q,
      ∀ f i, i ∈ L.L.regular →
        (centralTests (ordinarySourceChart M hβ) (sourceLeviSubgroup L C) ω.toMonoidHom).eval i
          (e f) = sourceWeightedDefect hα hβ hc hmX D χ hS f.val i := by
  let _ := sourceSmul X hc
  let _ := sourceSmul M (sourceLeviSubgroup_center L hc)
  let _ := Subgroup.normal_of_le_center (sourceLeviSubgroup_center L hc)
  let H := sourceChart_translation hα hc hmX
  let K := ordinarySource_translation hβ (sourceLeviSubgroup_center L hc) hm
  have hF := sourceLevi_compact_fibre L hc hα p hD hβ
  have hZ := sourceLeviSubgroup_closed L hC
  have he := ordinarySourceEpsilon_realizes hβ D A B hε
  have hθ := fun g => (ordinarySourceEpsilon_periodizable hβ D A B hε hc hα p hD
    (fun i hi => (hrow i hi).1) ω temp g).2.mpr (hsch g)
  have hq := isHeightProjection_mk (twistedHeight X.α) C
  have E := centralEpsilonDescent_iff (sourceChart X) (ordinarySourceChart M hβ) H χ dc hC hc hD hS
    K ω dz hZ (sourceLeviSubgroup_center L hc) hF ht hχ (sourceLevi_regular_stable L hc) temp he hθ
    (fun i => (twistedHeight X.α).height (L.L.chart.j i.val)) hrow hq (sG := Quotient.out)
    (fun a => Quotient.out_eq a) hr hrq
  refine ⟨centralEpsilonDescent (sourceChart X) (ordinarySourceChart M hβ) H χ dc hS
    K ω dz hZ (sourceLeviSubgroup_center L hc) hF temp he hθ hq (sG := Quotient.out)
    (fun a => Quotient.out_eq a) hr hrq, fun f => (E f _).mp rfl, ?_⟩
  exact fun e h => LinearMap.ext (fun f => (E f _).mpr (h f))

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
  (π : Representation ℂ (rationalPoints M.G) T) (hπ : IsAdmissible π)
  (laws : DescentLaws.{0}) {U : ProperSource M → Type y} [∀ j, TopologicalSpace (U j)]
  (u : ∀ j : ProperSource M, OrbitParameter j.1.α (U j))

include hC hD hm ht hχ hε hrow hsch hr hrq in
theorem rapid_sourceWeightedDefect
    (hd : ∀ j, (sourceFamily hβ laws u j).HasDescent D.invariant.integral (D.E.integral D.stable))
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hω : ∀ (z : sourceLeviSubgroup L C) (w : T), π z.val w = (ω z : ℂ) • w)
    (hexp : Character.distribution M.D.dg π hπ ∈
      Submodule.span ℂ (twistedForms (ordinarySourceChart M hβ) temp) ⊔
        (sourceCuspidalTests M).dualAnnihilator)
    (φ : centralAc (ordinaryChart M.D.reductive) (sourceLeviSubgroup L C) ω.toMonoidHom)
    (f : tests00 (centralCompactTests (sourceChart X) C χ.toMonoidHom S) q' X')
    (he : ∀ i ∈ L.L.regular,
      (centralTests (ordinarySourceChart M hβ) (sourceLeviSubgroup L C) ω.toMonoidHom).orbital i φ =
        sourceWeightedDefect hα hβ hc hmX D χ hS f.val i) :
    sourceTrace π hπ φ ∈ rapidSequences (sourceQuotient M (sourceLeviSubgroup L C)) := by
  let _ := sourceSmul X hc
  let _ := Subgroup.normal_of_le_center (sourceLeviSubgroup_center L hc)
  refine rapid_source_trace hβ (sourceChart X) (sourceChart_translation hα hc hmX) χ dc hC hc hD hS
    (sourceLeviSubgroup_center L hc) hm ω dz (sourceLeviSubgroup_closed L hC)
    (sourceLevi_compact_fibre L hc hα p hD hβ) ht hχ (sourceLevi_regular_stable L hc) temp
    (ordinarySourceEpsilon_realizes hβ D A B hε) ?_ (fun i => (twistedHeight X.α).height
      (L.L.chart.j i.val)) hrow (isHeightProjection_mk _ C) (sG := Quotient.out)
    (fun a => Quotient.out_eq a) hr hrq π hπ laws u hd hi hu hω hexp φ f he
  intro g
  exact (ordinarySourceEpsilon_periodizable hβ D A B hε hc hα p hD (fun i hi => (hrow i hi).1)
    ω temp g).2.mpr (hsch g)

end Langlands.Stabilization.Ordinary.Spectral
