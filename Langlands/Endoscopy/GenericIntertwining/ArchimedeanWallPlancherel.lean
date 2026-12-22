import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSpectrum

/-! # Smooth specialization from the unnormalized wall identities -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Filter Function _root_.Topology
open scoped _root_.Topology ComplexConjugate

universe u v b c i

/-- Approach `a` along the punctured line parallel to the imaginary axis. -/
def vertical (a : ℂ) : Filter ℂ :=
  map (fun t : ℝ => a + t * Complex.I) (𝓝[≠] (0 : ℝ))

instance (a : ℂ) : (vertical a).NeBot := by unfold vertical; infer_instance

theorem vertical_le (a : ℂ) : vertical a ≤ 𝓝[≠] a := by
  change Tendsto (fun t : ℝ => a + t * Complex.I) (𝓝[≠] (0 : ℝ)) (𝓝[≠] a)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun t : ℝ => a + t * Complex.I) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change a + t * Complex.I ≠ a
    exact fun h => mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
      (add_left_cancel (h.trans (add_zero a).symm))

theorem vertical_conj (D : WallSpectrum) {a : ℂ} (ha : a.re = 0) :
    ∀ᶠ z in vertical a, D.backward z = conj (D.forward z) := by
  apply eventually_map.mpr
  exact Eventually.of_forall fun t => D.backward_eq_conj (by simp [ha])

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {D : WallSpectrum} {a : ℂ}

attribute [local instance high] ParabolicPair.smoothInductionUniformSpace
  ParabolicPair.smoothInductionTopology

/-- The two unnormalized compositions in fixed measures, compared with the
reciprocal of the explicit product of densities. -/
def Plancherel (D : WallSpectrum)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))) (a : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] a, ProductScalar (A z).toLinearMap (B z).toLinearMap (D.density z)⁻¹

/-- Adjointness of the two unnormalized operators along a punctured vertical line. -/
def AdjointAlong
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))) (a : ℂ) : Prop :=
  ∀ᶠ z in vertical a, Paired (P.normalizedInductionEmbed σ (p z))
    (Q.normalizedInductionEmbed τ (q z)) (A z).toLinearMap (B z).toLinearMap

theorem Plancherel.inverse (hp : Plancherel D A B a) :
    ∀ᶠ z in 𝓝[≠] a, LeftInverse (D.backward z • B z) (D.forward z • A z) ∧
      RightInverse (D.backward z • B z) (D.forward z • A z) := by
  filter_upwards [hp, D.cancel a] with z h hc
  exact h.rescale hc

set_option maxHeartbeats 600000 in
theorem Plancherel.specialize (hp : Plancherel D A B a) (ha : a.re = 0)
    (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) (hp' : ContinuousAt p a) (hq' : ContinuousAt q a)
    (hA : Poles A a) (hB : Poles B a) (hadj : AdjointAlong A B a) :
    ∃ S T, SpecialValue A D.forward a S ∧ SpecialValue B D.backward a T ∧
      LeftInverse T S ∧ RightInverse T S ∧
      ∀ᶠ z in 𝓝 a, LeftInverse (normalized B D.backward a T z) (normalized A D.forward a S z) ∧
        RightInverse (normalized B D.backward a T z) (normalized A D.forward a S z) :=
  specialize_smooth (m := fun z => (D.density z)⁻¹) (vertical_le a) hσ hτ
    (hp'.tendsto.mono_left ((vertical_le a).trans nhdsWithin_le_nhds))
    (hq'.tendsto.mono_left ((vertical_le a).trans nhdsWithin_le_nhds))
    hA hB (D.forward_meromorphic a) (D.backward_meromorphic a) hp (D.cancel a) hadj
    (vertical_conj D ha)

variable {E : Type i} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {π : E →L[ℂ] ℂ} {r : E → P.ComplexDual} {s : E → Q.ComplexDual}
  {J : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))}
  {K : ∀ t, (Ind Q τ (s t)).IntertwiningMap (Ind P σ (r t))}

/-- Regularity, smooth continuity and isometry at one parameter. -/
def UnitaryAt (U : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))) (t : E) : Prop :=
  Continuous (U t) ∧
    (∀ F, ‖Q.normalizedInductionEmbed τ (s t) (U t F)‖ =
      ‖P.normalizedInductionEmbed σ (r t) F‖) ∧
    ∀ x y F L, AnalyticAt ℂ (pictureCoefficient x y U F L) t

theorem Along.unitaryAt {U : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t))}
    {c : ℂ → ℂ} {S : (Ind P σ (p a)).IntertwiningMap (Ind Q τ (q a))}
    (hu : Along π (𝓝 a) U (normalized A c a S)) (hv : SpecialValue A c a S)
    (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) {t : E} (ht : π t = a) : UnitaryAt U t :=
  ⟨hu.continuous hv hσ hτ ht, hu.isometry hv ht, hu.analyticAt hv (π.analyticAt t) ht⟩

set_option maxHeartbeats 900000 in
/-- Simultaneous specialization over the entire fiber through an imaginary coordinate. -/
theorem Plancherel.extend (hp : Plancherel D A B a) (ha : a.re = 0)
    (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) (hp' : ContinuousAt p a) (hq' : ContinuousAt q a)
    (hA : Poles A a) (hB : Poles B a) (hadj : AdjointAlong A B a)
    (v : E) (hv : π v = 1) (hr : Continuous r) (hs : Continuous s)
    (hJ : Along π (𝓝[≠] a) J A) (hK : Along π (𝓝[≠] a) K B) :
    ∃ (U : ∀ t, (Ind P σ (r t)).IntertwiningMap (Ind Q τ (s t)))
      (V : ∀ t, (Ind Q τ (s t)).IntertwiningMap (Ind P σ (r t))),
      (∀ t, π t ≠ a → U t = D.forward (π t) • J t ∧ V t = D.backward (π t) • K t) ∧
      (∀ t, π t = a → UnitaryAt U t ∧ UnitaryAt V t) ∧
      ∀ᶠ z in 𝓝 a, ∀ t, π t = z → LeftInverse (V t) (U t) ∧ RightInverse (V t) (U t) := by
  obtain ⟨S,T,hS,hT,_,_,hi⟩ := hp.specialize ha hσ hτ hp' hq' hA hB hadj
  have hconj := vertical_conj D ha
  have hpr : ∀ᶠ z in vertical a, ProductScalar (A z).toLinearMap (B z).toLinearMap
      (D.density z)⁻¹ := Filter.Eventually.filter_mono (vertical_le a) hp
  have hc := (D.cancel a).filter_mono (vertical_le a)
  have hu := isometry_on_approach (m := fun z => (D.density z)⁻¹) hpr hc hadj hconj
  have hw : ∀ᶠ z in vertical a, ∀ F, ‖P.normalizedInductionEmbed σ (p z)
      (D.backward z • B z F)‖ = ‖Q.normalizedInductionEmbed τ (q z) F‖ := by
    filter_upwards [hpr, hc, hadj, hconj] with z h hn h' hc'
    exact (h'.rescale hc').symm.isometry (h.rescale hn).2
  obtain ⟨U,hU,hU'⟩ := hS.extend (vertical_le a) hu
    (hasLifts_linear π v hv hr hs (vertical_le a)) hJ
  obtain ⟨V,hV,hV'⟩ := hT.extend (vertical_le a) hw
    (hasLifts_linear π v hv hs hr (vertical_le a)) hK
  exact ⟨U,V, fun t ht => ⟨hU t ht,hV t ht⟩, fun _ ht =>
    ⟨hU'.unitaryAt hS hσ hτ ht, hV'.unitaryAt hT hτ hσ ht⟩, hU'.inverse hV' hi⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
