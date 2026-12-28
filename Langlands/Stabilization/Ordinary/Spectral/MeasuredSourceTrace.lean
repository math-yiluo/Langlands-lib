import Langlands.Stabilization.Ordinary.Spectral.TransferDecay
import Langlands.Stabilization.Ordinary.Spectral.SourceWeightedTrace
import Langlands.Stabilization.Ordinary.Spectral.SourceClassTrace

/-! # The measured weighted defect as a linear family of rapidly decreasing source traces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

open CategoryTheory Langlands.GroupScheme Langlands.Endoscopy Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Local.EpsilonSchwartz
open Langlands.Stabilization.Local.Schwartz Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Hecke
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Filter MeasureTheory Langlands.BaseChange Langlands.Endoscopy.Weighted

open Langlands.Stabilization.Local.Spectral Langlands.Stabilization.Local.Twisted
open Langlands.Stabilization.Local.WeightedPadic Langlands.Stabilization.Local.EndoscopicSpectrum

namespace Langlands.Stabilization.Ordinary.Spectral

universe y v w z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  (hα : X.α = Iso.refl X.G) (hβ : M.α = Iso.refl M.G)
  {C : Subgroup (rationalPoints X.G)} (hc : C ≤ Subgroup.center (rationalPoints X.G))
  (hmX : ∀ c : C, CentralTranslation.Measures X (sourceCenter X (Subgroup.inclusion hc c)))

variable [CharZero F] {t : LocalTriplet X} {L : SourceLevi X M} (D : ComparisonInputs t L)
  (χ : SmoothUnitaryCharacter C) {S : Set (Regular X.α)}
  (hS : let _ := sourceSmul X hc; ∀ j, ∃ (c : C) (k : Regular X.α), k ∈ S ∧ c • k = j)

/-- All almost compact representatives with the prescribed regular
orbital integrals of the endoscopic minus invariant row. -/
def sourceDefectLifts (ω : SmoothUnitaryCharacter (sourceLeviSubgroup L C))
    (f : (centralCompactTests (sourceChart X) C χ.toMonoidHom S).Q) :
    Set (centralAc (ordinaryChart M.D.reductive) (sourceLeviSubgroup L C) ω.toMonoidHom) :=
  {φ | ∀ i ∈ L.L.regular,
    (centralTests (ordinarySourceChart M hβ) (sourceLeviSubgroup L C) ω.toMonoidHom).orbital i φ =
      sourceWeightedDefect hα hβ hc hmX D χ hS f i}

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
  {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {e : HeightImage M.α ≃+ Λ} {κ : Type z} {coroot : κ → V}
  {N : Type} [PartialOrder N] [Fintype N] [OrderBot N] [OrderTop N]
  {G : N → SourceSpace F} {J : ∀ g, SourceLevi (G g) M} {P : PointFamily.{v} J}
  {K : CompactSystem (fun g => (G g).tests)} {H : PointLaws P K}
  {Y : CharacterTower H} {O : OrdinaryMaps H} {mP : PointMeasures P}
  {A : StableCoordinates M} (R : MeasuredPair.{v,w} D A mP O)
  {a : HeightImage (G ⊥).α ≃+ Λ} {τ : Y.I ⊥ → Dist M.tests} (B : StableCoordinates X)
  (hΛ : FullLattice Λ) (hY : Y.Represents O) (hs : smoothWeightsAt Y ⊥) (ha : R.Aligned Y e a τ)
  (hε : Realizes (Twisted.chart M) X.tests A.coord.index B.coord.index
    (Twisted.exceptional t B.coord.P.value) L.L.regular D.invariant.integral (D.E.integral D.stable)
    A.coord.param R.difference (Twisted.epsilon D B.coord))
  (hrow : let _ := sourceSmul M (sourceLeviSubgroup_center L hc)
          ∀ i : Regular M.α, i ∈ L.L.regular →
          IsWeightedSlice (sourceChart X) (sourceLeviCenterEquiv L hc hα p).symm
            ((twistedHeight X.α).height (L.L.chart.j i.val))
            (fun j : Regular M.α => (D.E.integral D.stable - D.invariant.integral) (M.tests.eval j)) i)
  (temp : Set (M.tests.Q →ₗ[ℂ] ℂ))
  (hspan : ∀ g : Twisted.tests t B.coord.P.value,
    ∀ T ∈ matchingForms (sourceChart M) (sourceLeviSubgroup L C) ω.toMonoidHom temp,
      T ∈ Submodule.span ℂ (Set.range τ) ∧
      T ∈ Submodule.span ℂ {d | SpectralExpansion D.E e coroot (R.endoscopicClass g.val) d})
  {W' : Type*} [TopologicalSpace W'] {q' : S → W'} {X' : Set W'} {r : Regular X.α → S}
  (hr : let _ := sourceSmul X hc; ∀ j, ∃ c : C, c • (r j).val = j)
  (hrq : ∀ y ∈ Twisted.exceptional t B.coord.P.value, ∃ y' ∈ X',
    Tendsto r (classFilter B.coord.index y) (classFilter q' y'))

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
  (π : Representation ℂ (rationalPoints M.G) T) (hπ : IsAdmissible π)
  (laws : DescentLaws.{0}) {U : ProperSource M → Type y} [∀ j, TopologicalSpace (U j)]
  (u : ∀ j : ProperSource M, OrbitParameter j.1.α (U j))

include hC hD hm ht hχ hΛ hY hs ha hε hrow hspan hr hrq in
theorem existsUnique_measuredSourceTrace
    (hd : ∀ j, (sourceFamily hβ laws u j).HasDescent D.invariant.integral (D.E.integral D.stable))
    (hi : π.IsIrreducible) (hu : IsUnitarizable π)
    (hω : ∀ (z : sourceLeviSubgroup L C) (w : T), π z.val w = (ω z : ℂ) • w)
    (hexp : Character.distribution M.D.dg π hπ ∈
      Submodule.span ℂ (twistedForms (ordinarySourceChart M hβ) temp) ⊔
        (sourceCuspidalTests M).dualAnnihilator)
    : ∃! c : tests00 (centralCompactTests (sourceChart X) C χ.toMonoidHom S) q' X' →ₗ[ℂ]
        rapidSequences (sourceQuotient M (sourceLeviSubgroup L C)),
      ∀ f, (sourceDefectLifts hα hβ hc hmX D χ hS ω f.val).Nonempty ∧
        ∀ φ ∈ sourceDefectLifts hα hβ hc hmX D χ hS ω f.val,
          (c f).val = sourceTrace π hπ φ := by
  have hsch := fun g => schwartz_measured_epsilon R B hΛ hY hs ha hε g _ (hspan g)
  obtain ⟨d, hd', _⟩ := existsUnique_sourceWeightedDefect hα hβ hc hmX D χ hS dc hC hD p hm
    ω dz ht hχ A.coord B.coord hε hrow temp hsch hr hrq
  let C₀ := centralTests (ordinarySourceChart M hβ) (sourceLeviSubgroup L C) ω.toMonoidHom
  let A₀ := tests00 (centralCompactTests (sourceChart X) C χ.toMonoidHom S) q' X'
  let tr := sourceClassTrace hβ π hπ (sourceTrace_kernel hβ π hπ temp hexp)
    (Z := sourceLeviSubgroup L C) (ζ := ω.toMonoidHom)
  have lift (f : A₀) : (sourceDefectLifts hα hβ hc hmX D χ hS ω f.val).Nonempty := by
    obtain ⟨φ, hφ⟩ := C₀.kernel.mkQ_surjective (d f)
    refine ⟨φ, fun i hi => ?_⟩
    exact (congrArg (C₀.eval i) hφ).trans (hd' f i hi)
  have eq (f : A₀) (φ) (hφ : φ ∈ sourceDefectLifts hα hβ hc hmX D χ hS ω f.val) :
      tr (d f) = sourceTrace π hπ φ := by
    have hclass : d f = C₀.classOf φ := by
      apply centralToAlmost_injective (ordinarySourceChart M hβ)
      apply sub_eq_zero.mp
      rw [← map_zero (ordinarySourceEpsilon hβ D B.coord)]
      apply (ordinarySourceEpsilon_realizes hβ D A.coord B.coord hε).2.1
      intro i hi'
      rw [map_sub, eval_centralToAlmost, eval_centralToAlmost, hd' f i hi',
        Submodule.coe_zero, map_zero, sub_eq_zero]
      exact (hφ i hi').symm
    rw [hclass]
    rfl
  have htr (f : A₀) : (tr.comp d) f ∈ rapidSequences (sourceQuotient M (sourceLeviSubgroup L C)) := by
    obtain ⟨φ, hφ⟩ := lift f
    rw [LinearMap.comp_apply, eq f φ hφ]
    exact rapid_sourceWeightedDefect hα hβ hc hmX D χ hS dc hC hD p hm ω dz ht hχ A.coord B.coord
      hε hrow temp hsch hr hrq π hπ laws u hd hi hu hω hexp φ f hφ
  refine ⟨(tr.comp d).codRestrict _ htr, fun f => ⟨lift f, eq f⟩, ?_⟩
  intro c hc'
  refine LinearMap.ext fun f => Subtype.ext ?_
  obtain ⟨φ, hφ⟩ := lift f
  exact ((hc' f).2 φ hφ).trans (eq f φ hφ).symm

end Langlands.Stabilization.Ordinary.Spectral
