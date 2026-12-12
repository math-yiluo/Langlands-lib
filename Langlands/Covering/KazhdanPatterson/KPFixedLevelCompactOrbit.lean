import Langlands.Covering.CentralCoverCompactAverageSmooth
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSectionTransport
import Langlands.Covering.KazhdanPatterson.KPFixedLevelCompactControl
import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw
import Langlands.Global.ArchimedeanSmoothAdjointCoefficients

/-! # Compact right orbits of fixed-level Eisenstein sections -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter NumberField Set
open Langlands.Covering Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

private theorem continuous_envelopingDerivative_comp_mul_right
    {K : Type*} [Field K] [NumberField K] {r : ℕ} {E : Type*}
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* AdelicGL K r}
    (hp : IsLocalHomeomorph p) {f : E → ℂ} (hs : IsArchimedeanSmooth p f)
    (hL : HasFiniteLevel p f) (a : ArchimedeanGL.EnvelopingAlgebra K r) :
    Continuous (fun x : E × E => envelopingDerivative p a (fun y => f (y * x.1)) x.2) := by
  obtain ⟨m, b, c, hc⟩ := ArchimedeanGL.envelopingConjugationSmoothCoefficients K r a
  let k (x : E × E) := AdelicGL.infinite K r (p x.1)
  have hk : Continuous k := (AdelicGL.infinite K r).continuous.comp
    (hp.continuous.comp continuous_fst)
  let F (i : Fin m) (x : E × E) := (c i).val (k x)⁻¹ * envelopingDerivative p (b i) f (x.2 * x.1)
  have hF (i : Fin m) : Continuous (F i) :=
    ((ArchimedeanGL.continuous K r (c i)).comp hk.inv).mul
      ((continuous_of_archimedeanSmooth_of_hasFiniteLevel hp
        (hs.envelopingDerivative hp.isOpenMap (b i)) (hL.envelopingDerivative hp hs (b i))).comp
          (continuous_snd.mul continuous_fst))
  refine (continuous_finsetSum Finset.univ fun i _ => hF i).congr ?_
  intro x
  have h := envelopingDerivative_comp_mul_right hp.isOpenMap hs
    (ArchimedeanGL.envelopingConjugation K r (k x)⁻¹ a) x.1 x.2
  rw [← show k x = AdelicGL.infinite K r (p x.1) from rfl,
    ArchimedeanGL.envelopingConjugation_inv, AlgEquiv.apply_symm_apply,
    ← ArchimedeanGL.envelopingConjugation_inv, hc] at h
  rw [h]
  let J := envelopingDerivativeLinear hp.isOpenMap hs
  change _ = J (∑ i, (c i).val (k x)⁻¹ • b i) (x.2 * x.1)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F]
  rfl

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω
local notation "std" => GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)
local notation "k" => kpSectionGrowthExponent K l

/-- The right orbit of an inducing section under a compact subgroup is continuous in
one fixed-level section space, with the growth exponent of its inducing character. -/
def KPFixedLevelCompactOrbitStatement [Finite A] (hr : 0 < r)
    (hstd : GroupScheme.IsClosedSubgroup std)
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
    (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
    (B : Subgroup E) [CompactSpace B] : Prop :=
  IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ f ∈ 𝒮, ∃ L : Subgroup E, IsFiniteLevelSubgroup (linearSchemeProjection p) L ∧
    ∃ v : B → kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω
      hsmooth hcalc std hr hstd (k : ℝ) L, Continuous v ∧
    ∀ b : B, kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
      hsmooth hcalc std hr hstd (k : ℝ) L (v b) = fun g => f (g * b)

set_option maxHeartbeats 800000 in
/-- Compact right translates have a common finite level and vary continuously there. -/
theorem kpFixedLevelCompactOrbit [Finite A] (hr : 0 < r) (hstd : GroupScheme.IsClosedSubgroup std)
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
    (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
    (B : Subgroup E) [CompactSpace B] :
    KPFixedLevelCompactOrbitStatement D c hOpen hπ hA σ hσ (ε := ε) (ω := ω) (l := l)
      hr hstd hsmooth hcalc B := by
  intro hω hl f hf
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  have hs : IsSmoothFunction (kpCoverProjection D) f := by
    apply (isSmoothFunction_generalLinear_iff (kpCoverProjection D) f).mpr
    rw [generalLinearMatrixProjection_kpCoverProjection]
    exact ⟨hf.1.1, hf.1.2.1, hf.1.2.2.1⟩
  obtain ⟨L, hL, hfL⟩ := hs.2.2
  obtain ⟨L', hL', hconj⟩ := exists_isFiniteLevelSubgroup_conj_le B hL
  have ht (b : B) : (fun g => f (g * b)) ∈ 𝒮 :=
    kpEisensteinSections_comp_mul_right D c hOpen hπ hA σ hσ hf b
  have htL (b : B) : IsRightInvariantUnder L' (fun g => f (g * b)) := by
    intro a ha g
    change f (g * a * b) = f (g * b)
    have heq : g * a * (b : E) = g * b * ((b : E)⁻¹ * a * b) := by group
    rw [heq, hfL _ (hconj b a ha)]
  let v (b : B) := kpFixedLevelSectionSpace.ofSection D c hOpen hπ hA σ hσ hω hl
    hsmooth hcalc hr hstd L' (fun g => f (g * b)) (ht b) (htL b)
  have hv (b : B) : kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
      hsmooth hcalc std hr hstd (k : ℝ) L' (v b) = fun g => f (g * b) := rfl
  refine ⟨L', hL', v, ?_, hv⟩
  apply kpFixedLevelSectionSpace.continuous_of_compactEnvelopingDerivatives D c hOpen hπ hA σ hσ
    hl hsmooth hcalc hr hstd L' v
  intro a C hC b₀ δ hδ
  simp only [hv]
  let F (x : B × E) := envelopingDerivative p a (fun g => f (g * x.1)) x.2
  have hF : Continuous F :=
    (continuous_envelopingDerivative_comp_mul_right
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ) hf.1.2.1 hf.1.2.2.1 a).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hdiff : Continuous (fun x : B × E => ‖F x - F (b₀, x.2)‖) :=
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
  apply hC.eventually_forall_of_forall_eventually
  intro g _
  exact hdiff.continuousAt.eventually_lt continuousAt_const (by simpa only [sub_self, norm_zero])

end Langlands.KazhdanPatterson
