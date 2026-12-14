import Langlands.Representation.RealReductive.CartanLocalization
import Langlands.Representation.RealReductive.CartanLocalHaar
import Langlands.Representation.RealReductive.ConnectedWeylIntegrationStatement
import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Langlands.Representation.RealReductive.QuadraticWeylFormula

/-! # Constructing the local quadratic Weyl comparison -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.QuotientIntegration
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {r : ℕ}

private local instance lieMeasurable (R : RealReductiveGroup A G) : MeasurableSpace R.lieAlgebra :=
  borel _
private local instance lieBorel (R : RealReductiveGroup A G) : BorelSpace R.lieAlgebra := ⟨rfl⟩

/-- An adjoint-invariant smooth factor that does not change the leading
group stationary phase constant. -/
def IsNormalizedPhaseWeight (R : RealReductiveGroup A G) (W : R.lieAlgebra → ℂ) : Prop :=
  ContDiff ℝ ∞ W ∧ W 0 = 1 ∧ ∀ g X, W (R.adjoint g X) = W X

theorem isNormalizedPhaseWeight_one : R.IsNormalizedPhaseWeight 1 :=
  ⟨contDiff_const,rfl,fun _ _ => rfl⟩

private theorem smooth_quadraticWeylWeight {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    {W : R.lieAlgebra → ℂ} (hW : R.IsNormalizedPhaseWeight W)
    {a : 𝔥 → ℂ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    ContDiff ℝ ∞ (quadraticWeylWeight 𝔥 a W) ∧ HasCompactSupport (quadraticWeylWeight 𝔥 a W) ∧
      tsupport (quadraticWeylWeight 𝔥 a W) ⊆ tsupport a := by
  have hs : tsupport (quadraticWeylWeight 𝔥 a W) ⊆ tsupport a := by
    refine closure_mono fun x hx => ?_
    change a x ≠ 0
    intro h
    exact hx (by simp [quadraticWeylWeight,h])
  exact ⟨(contDiff_const.mul ha).mul (hW.1.comp 𝔥.toSubmodule.subtypeL.contDiff),
    hac.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩

set_option maxHeartbeats 2400000 in
/-- The window on each Cartan may be confined to a prescribed neighborhood,
uniformly for every compact test and every Schwartz approximation. -/
theorem exists_quadraticWeylFormula [ConnectedSpace G] (hw : ConnectedWeylIntegrationStatement R)
    (hp : ExponentialHaarPullbackStatement R) (hl : LocalCartanOrbitalContinuityStatement R)
    (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    {H : Fin r → LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsWeylCartanFamily H)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (η : ∀ i, Measure (R.cartanSubgroup (H i))) [∀ i, (η i).IsHaarMeasure]
    [∀ i, IsMulRightInvariant (η i)]
    (ν : ∀ i, Measure (LeftQuotient (R.cartanSubgroup (H i))))
    (hc : ∀ i, IsCompatible (R.cartanSubgroup (H i)) μ (η i) (ν i))
    {W : R.lieAlgebra → ℂ} (hW : R.IsNormalizedPhaseWeight W)
    (D : ∀ i, Set (H i)) (hD : ∀ i, D i ∈ 𝓝 0) :
    ∃ q : QuadraticWeylFormula h₀ H ν W, ∀ i, tsupport (q.a i) ⊆ D i := by
  have := R.locallyCompactSpace_zeroGroup
  obtain ⟨ho,hp'⟩ := R.segmentSource_haar h₀ hp
  obtain ⟨σ,hσ,j,hj,hj0,hint⟩ := hp' μ
  choose δ hδ herr using fun i => exists_cartanQuadraticError hl hI h₀ inferInstance (hh.1 i) (hc i)
  choose U τ hu h0 hi _hop hτ hchange using fun i => R.exists_fullCartanExp_haar h₀ (hh.1 i) (η i)
  let E (i : Fin r) := D i ∩ {X : H i | ‖X‖ < δ i}
  have hE (i : Fin r) : E i ∈ 𝓝 0 := inter_mem (hD i)
    ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hδ i))
  choose N hN hwin using fun i => exists_cartanWindow (ν := ν i) h₀ (hh.1 i)
    (e := R.fullCartanExp h₀ (hh.1 i)) (fun _ => rfl) (hu i) (h0 i) (hi i) (hchange i) (E i) (hE i)
  obtain ⟨χ,hχ,hχ1,hci,hs,hn⟩ := R.exists_cartanSegmentCutoff h₀ H hh.1 N hN
  choose a ha hac has ha1 hcart using fun i => hwin i χ hχ hχ1 hs hci (hn i)
  refine ⟨⟨σ,hσ,τ,hτ,a,ha,hac,ha1,?_,?_⟩,fun i _ hx => (has i hx).1⟩
  · intro f hf hfc
    let M (s : ℝ) := R.segmentMultiplier h₀ χ (R.phaseFactor W s)
    have hM (s : ℝ) : Continuous (M s * f) :=
      (R.continuous_segmentMultiplier h₀ ho hs hχ.continuous
        (R.continuous_phaseFactor hW.1.continuous s)).mul hf.continuous
    have hweyl (s : ℝ) := hw hI h₀ r H hh μ η ν hc (M s * f)
      ((hM s).integrable_of_hasCompactSupport hfc.mul_left)
    have ht (i : Fin r) := hcart i W hW.2.2 (Nat.card (R.cartanWeylGroup (H i)) : ℂ)⁻¹ f
      (fun s => integrable_cartanWeylTerm (hh.1 i).1 (hc i) (hM s) ((hweyl s).1 i).2)
    refine ⟨fun i => (ht i).1, R.segmentAmplitude h₀ χ W j f,
      R.contDiff_segmentAmplitude h₀ hs hχ hW.1 hj hfc hf,
      (R.segmentAmplitude_support h₀ hs hfc W j).1,
      R.segmentAmplitude_zero h₀ hχ1.eq_of_nhds hW.2.1 hj0 f, ?_⟩
    intro s
    exact (R.quadraticIntegral_segmentAmplitude h₀ ho hint hs hχ.continuous hW.1.continuous
      hfc hf.continuous s).trans ((hweyl s).2.trans (Finset.sum_congr rfl fun i _ => ((ht i).2 s).symm))
  · intro i
    have : (τ i).IsAddHaarMeasure := hτ i
    obtain ⟨hw',hc',hs'⟩ := smooth_quadraticWeylWeight hW (ha i) (hac i)
    exact herr i (τ i) _ hw' hc' (fun _ hx => (has i (hs' hx)).2)

end Langlands.RealReductive.RealReductiveGroup
