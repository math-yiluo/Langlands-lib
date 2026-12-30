import Langlands.Stabilization.Local.TwistedTemperedEpsilon
import Langlands.Stabilization.Local.TwistedTemperedThetaProof
import Langlands.Stabilization.Local.TwistedHaarSchwartzProof

/-! # Finite elliptic detection on the compact components of epsilon -/

noncomputable section
open MeasureTheory
open scoped TensorProduct
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz EndoscopicSpectrum
open WeightedPadic GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}

private theorem component_cusp (q : cuspAlmost M) (y : HeightImage M.α) :
    (sourceChart M).component y q.val ∈ cuspCompact M := by
  change EpsilonBound.Cuspidal (M := M)
    ((sourceChart M).ofCompact ((sourceChart M).component y q.val))
  intro R W hw p
  rw [OrbitalChart.eval_ofCompact, OrbitalChart.eval_component, q.property W hw p, mul_zero]

private theorem bottom_range {Y : SourceSpace F} (b : M = Y) {Idx : Type}
    (tr : Idx → Dist Y.tests) (hr : Set.range tr = temperedTraces Y) :
    Set.range (fun i => (tr i).comp (transportTestClass b)) = temperedTraces M := by
  subst Y
  exact hr

private theorem detect_coefficients [CharZero F]
    {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {e : HeightImage M.α ≃+ Λ} {κ : Type} {r : κ → V} {E : LeviTransfers L}
    {t : (sourceChart M).almost.Q} (hd : EllipticDetection E e r t)
    (q : cuspAlmost M) (χ : Dist M.tests) (hχ : χ ∈ Submodule.span ℂ (temperedTraces M)) :
    ∃ ψ ∈ Submodule.span ℂ (temperedTraces M) ⊓
        Submodule.span ℂ {δ : Dist M.tests | Nonempty (EllipticExpansion E e r t δ)},
      classCoefficient (sourceChart M) χ q.val = classCoefficient (sourceChart M) ψ q.val := by
  let Z := Submodule.span ℂ (temperedTraces M) ⊓
    Submodule.span ℂ {δ : Dist M.tests | Nonempty (EllipticExpansion E e r t δ)}
  let d := (cuspCompact M).subtype.dualMap
  have hin : Submodule.span ℂ (temperedTraces M) ≤ (Z.map d).comap d := by
    refine Submodule.span_le.mpr ?_
    intro δ hδ
    obtain ⟨n, ρ, hρ, htest⟩ := hd δ hδ
    have hker : (⨅ i, LinearMap.ker (d (ρ i))) ≤ LinearMap.ker (d δ) := by
      intro x hx
      exact htest x.val x.property fun i =>
        (iInf_le (fun i => LinearMap.ker (d (ρ i))) i : _ ≤ _) hx
    have hs : Submodule.span ℂ (Set.range fun i => d (ρ i)) ≤ Z.map d := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨ρ i, ⟨(hρ i).1, Submodule.subset_span (hρ i).2⟩, rfl⟩
    exact hs (mem_span_of_iInf_ker_le_ker hker)
  obtain ⟨ψ, hψ, he⟩ : d χ ∈ Z.map d := hin hχ
  refine ⟨ψ, hψ, ?_⟩
  funext y
  exact LinearMap.congr_fun he.symm ⟨_, component_cusp q y⟩

theorem twistedTemperedEpsilon : TwistedTemperedEpsilonStatement.{v,w} := by
  intro laws cmp support poly wt F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R B I J
    hi hj exp cov T Q
  obtain ⟨E, u, hid, rep, spec⟩ := twistedHaarSchwartz R B I J hi hj exp cov
  refine ⟨E, u, hid, rep, ?_⟩
  intro V _ _ Λ full e
  obtain ⟨p, hp, result⟩ := spec full e
  refine ⟨p, hp, ?_⟩
  intro Y sol a κ r b hk blocks f dm _ x g detect π
  let W := Y.tower laws
  obtain ⟨hr, comparison⟩ := Y.realization laws cmp support
  have hW : W.Represents O := by
    intro l m h f'
    obtain ⟨hΦ, eq⟩ := comparison l m h
    refine (eq hΦ f' _).mpr ?_
    obtain ⟨Φ, hsol, hres⟩ := sol l m h
    rw [← hres, hΦ.unique hsol hΦ.exists.choose_spec]
    rfl
  let Z := Submodule.span ℂ (temperedTraces M) ⊓
    Submodule.span ℂ {δ : Dist M.tests | Nonempty (EllipticExpansion C.E e r (R.endoscopicClass x.val) δ)}
  have hZ : Z ≤ (Submodule.span ℂ (Set.range fun i => (W.trace ⊥ i).comp (transportTestClass b)) ⊓
      Submodule.span ℂ {δ : Dist M.tests | Nonempty (EllipticExpansion C.E e r (R.endoscopicClass x.val) δ)})
      ⊔ inducedForms C I := by
    rw [bottom_range b (W.trace ⊥) (hr ⊥)]
    exact le_sup_left
  obtain ⟨hs, hrep⟩ := result W hW a r (transportTestClass b) hk
    (blocks.rational laws poly wt full) f dm Z hZ
  let q := HaarLine.testCoord dm (cuspAlmost M) (E f)
  have good (χ : Dist M.tests) (hχ : χ ∈ Submodule.span ℂ π) :
      EndoscopicSpectrum.Good (p ∘ r) (classCoefficient (sourceChart M) χ q.val) := by
    obtain ⟨ψ, hψ, he⟩ := detect_coefficients detect q χ hχ
    rw [he]
    exact ⟨hs.1 ψ hψ, hs.2 ψ hψ⟩
  have hspec : HasSpectrum (sourceChart M) (p ∘ r) (Submodule.span ℂ π) q.val :=
    ⟨fun χ hχ => (good χ hχ).1, fun χ hχ => (good χ hχ).2⟩
  have hc : (sourceChart M).almost.classOf g = q.val := (rep f dm).1
  refine ⟨hspec, hrep.1, hrep.2.1, ?_, ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    erw [← (orbitalClassCoefficient (sourceChart M)).1 ψ g, hc]
    exact hspec.1 ψ hψ
  · intro ψ hψ
    obtain ⟨j, hj, hj'⟩ := hspec.2 ψ hψ
    refine ⟨j, hj, ?_⟩
    unfold spectralFunction
    erw [← (orbitalClassCoefficient (sourceChart M)).1 ψ g, hc]
    exact hj'

end Langlands.Stabilization.Local.Twisted
