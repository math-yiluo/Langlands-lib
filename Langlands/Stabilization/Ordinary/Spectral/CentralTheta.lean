import Langlands.Stabilization.Ordinary.Spectral.CentralHeightProjection
import Langlands.Stabilization.Ordinary.Spectral.OrbitalDescent
import Langlands.Stabilization.Ordinary.Spectral.ThetaChange

/-! # Central averaging of the recursive stable theta operator -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Spectral Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open CompactSystem

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w r k t z

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {J : ι → LeviChart.{u,t,v}}
  {B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {L : Type*} [AddCommGroup L] {D : HeightChart M L} {I : Type*} {O : OrbitalChart D I}
  {j : ι} {C : Subgroup (J j).G} {Z : Subgroup M} [SMul Z I]

/-- Initial height and translation identities on ordinary weighted maps,
together with compatible changes of compact maps and proper transfer. -/
structure CentralTheta (P : CentralHeightProjection (J j).height D C Z)
    (O : OrbitalChart D I) (K : CompactSystem (fun i => (J i).orb.compact))
    (S : StableSystem.{u,v,w,r,k} (fun i => (J i).orb.compact) B W)
    (φ : ∀ i, SchwartzBruhat (J i).G →ₗ[ℂ] U) (p : U →ₗ[ℂ] O.almost.Q) where
  recursion : K.Recursion φ (K.compactTheta φ)
  lower : ∀ i s, S.Descends (fun h => p.comp (K.compactTheta φ h)) (S.child i s)
  cut : ((J j).A → ℂ) → ThetaChange K S
  cut_test : ∀ b f, (cut b).test j f = (J j).height.compactCut b f
  cut_value : ∀ b i f y, O.almost.eval y (p (φ i ((cut b).test i f))) =
    b (P.proj (O.ht y)) * O.almost.eval y (p (φ i f))
  shift : C → ThetaChange K S
  shift_test : ∀ c f, (shift c).test j f = TestFunction.leftTranslate c.val f
  shift_value : ∀ c i f y, O.almost.eval (P.central c • y) (p (φ i ((shift c).test i f))) =
    O.almost.eval y (p (φ i f))

namespace CentralTheta

variable {P : CentralHeightProjection (J j).height D C Z}
  {K : CompactSystem (fun i => (J i).orb.compact)}
  {S : StableSystem.{u,v,w,r,k} (fun i => (J i).orb.compact) B W}
  {φ : ∀ i, SchwartzBruhat (J i).G →ₗ[ℂ] U} {p : U →ₗ[ℂ] O.almost.Q}
  (R : CentralTheta P O K S φ p)

/-- The stable subtraction on the class of an ordinary compact test. -/
def ordinary (_R : CentralTheta P O K S φ p) : SchwartzBruhat (J j).G →ₗ[ℂ] O.almost.Q :=
  (S.stableTheta p (K.compactTheta φ) j).comp (J j).orb.compact.classOf

theorem height (f : SchwartzBruhat (J j).G) (b : (J j).A → ℂ) (y : I) :
    O.almost.eval y (R.ordinary ((J j).height.compactCut b f)) =
      b (P.proj (O.ht y)) * O.almost.eval y (R.ordinary f) := by
  rw [← R.cut_test]
  exact (R.cut b).stableTheta_change (O.almost.eval y)
    (b (P.proj (O.ht y)) • O.almost.eval y) φ _ R.recursion p
    (fun i g => R.cut_value b i g y) R.lower j f

theorem translate (c : C) (f : SchwartzBruhat (J j).G) (y : I) :
    O.almost.eval (P.central c • y) (R.ordinary (TestFunction.leftTranslate c.val f)) =
      O.almost.eval y (R.ordinary f) := by
  rw [← R.shift_test]
  exact (R.shift c).stableTheta_change (O.almost.eval (P.central c • y))
    (O.almost.eval y) φ _ R.recursion p (fun i g => R.shift_value c i g y) R.lower j f

variable [Z.Normal] [MeasurableSpace Z] [BorelSpace Z]
  [C.Normal] [MeasurableSpace C] [BorelSpace C]
  (H : OrbitalTranslation O Z) (ω : SmoothUnitaryCharacter Z) (χ : SmoothUnitaryCharacter C)
  (hr : ∀ c, ω (P.central c) = χ c)
  (dz : Measure Z) [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set M)) (hc : Z ≤ Subgroup.center M)
  (dc : Measure C) [dc.IsHaarMeasure] (hC : IsClosed (C : Set (J j).G))
  (hcentral : C ≤ Subgroup.center (J j).G)

/-- Central stable theta on compact input modulo the center, given by
averaging the recursive output of any compact lift. -/
def central : CentralCharacterTest C χ →ₗ[ℂ] (centralTests O Z ω.toMonoidHom).Q :=
  descendOrbital H ω P.compact_target (isHeightProjection_mk D Z) dz hZ hc χ dc hC hcentral
    P.central hr (P.restrict (isHeightProjection_mk D Z) R.ordinary R.height) R.translate

theorem eval_central {f : SchwartzBruhat (J j).G} {F : CentralCharacterTest C χ}
    (hf : CentralCharacterTest.average χ dc hC hcentral f = F) (y : I) :
    (centralTests O Z ω.toMonoidHom).eval y (R.central H ω χ hr dz hZ hc dc hC hcentral F) =
      ∫ z : Z, (ω z : ℂ) * O.almost.eval (z • y) (R.ordinary f) ∂dz :=
  eval_descendOrbital H ω P.compact_target (isHeightProjection_mk D Z) dz hZ hc χ dc hC hcentral
    P.central hr (P.restrict (isHeightProjection_mk D Z) R.ordinary R.height) R.translate hf y

theorem central_cut (b : (J j).A → ℂ)
    (hb : ∀ (x : (J j).A) (c : C), b (x + (J j).height.linear (Additive.ofMul c.val)) = b x)
    {F F' : CentralCharacterTest C χ}
    (hf : ∀ g, F' g = b ((J j).height.height g) * F g) (y : I) :
    (centralTests O Z ω.toMonoidHom).eval y (R.central H ω χ hr dz hZ hc dc hC hcentral F') =
      b (P.proj (O.ht y)) *
        (centralTests O Z ω.toMonoidHom).eval y (R.central H ω χ hr dz hZ hc dc hC hcentral F) := by
  obtain ⟨f, he⟩ := average_surjective hC hcentral χ dc F
  have he' : CentralCharacterTest.average χ dc hC hcentral ((J j).height.compactCut b f) = F' := by
    apply Subtype.ext
    funext g
    rw [hf, ← he, CentralCharacterTest.average_apply, CentralCharacterTest.average_apply,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with c
    change (χ c : ℂ) * (b ((J j).height.height (c.val * g)) * f _) = _
    rw [height_mul_left, hb, mul_left_comm]
  rw [R.eval_central H ω χ hr dz hZ hc dc hC hcentral he',
    R.eval_central H ω χ hr dz hZ hc dc hC hcentral he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨c, rfl⟩ := P.onto z
  rw [R.height, H.height, P.translate, hb, mul_left_comm]

theorem rapid {E : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} [DiscreteTopology Λ] {D : HeightChart M Λ} {O : OrbitalChart D I}
    {P : CentralHeightProjection (J j).height D C Z} {p : U →ₗ[ℂ] O.almost.Q}
    (R : CentralTheta P O K S φ p)
    (H : OrbitalTranslation O Z) (hr : ∀ c, ω (P.central c) = χ c)
    (hΛ : FullLattice Λ) (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    {κ : Type z} (coroot : κ → E) {temp : Set (O.compact.Q →ₗ[ℂ] ℂ)}
    (hφ : ∀ i f, ∀ T ∈ matchingForms O Z ω.toMonoidHom temp,
      IsWeightedFourier σ coroot (fun x => T (O.component x (p (φ i f)))))
    {s : (Λ ⧸ centralPeriods D Z) → Λ}
    (hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods D Z)))
    {T : O.compact.Q →ₗ[ℂ] ℂ} (ht : T ∈ matchingForms O Z ω.toMonoidHom temp)
    (F : CentralCharacterTest C χ) :
    centralClassCoefficient O s T (R.central H ω χ hr dz hZ hc dc hC hcentral F) ∈
      rapidSequences (Λ ⧸ centralPeriods D Z) := by
  obtain ⟨f, rfl⟩ := average_surjective hC hcentral χ dc F
  rw [central, descendOrbital_average H ω P.compact_target (isHeightProjection_mk D Z)
    dz hZ hc χ dc hC hcentral P.central hr
    (P.restrict (isHeightProjection_mk D Z) R.ordinary R.height) R.translate f]
  refine rapid_orbitalPeriodization ω dz hZ hc H P.compact_target hs
    (temp := matchingForms O Z ω.toMonoidHom temp) ?_ ⟨ht, ht.2⟩
  exact stableTheta_height O (AddEquiv.refl Λ) _ K φ p hΛ σ coroot hφ S j
    ((J j).orb.compact.classOf f)

end CentralTheta

end Langlands.Stabilization.Ordinary.Spectral
