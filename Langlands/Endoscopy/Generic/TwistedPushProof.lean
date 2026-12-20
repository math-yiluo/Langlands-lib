import Langlands.Endoscopy.Generic.TwistedPush
import Langlands.HarmonicAnalysis.Distribution.RenardUniformDensityProof
import Langlands.HarmonicAnalysis.Distribution.RenardHaarLeftProof
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Haar factorization for twisted descent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Hecke.TestFunction
open HarmonicAnalysis.Distribution

universe g h

namespace TwistedPush

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {θ : MulAut G} {ι : H →* G} {V : Set H}
    {P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G}

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem integral_twist (θ : MulAut G) (a : G) (f : G → ℂ) :
    (∫ x, f (a * x * (θ a)⁻¹) ∂μ) = ∫ x, f x ∂μ := by
  rw [integral_mul_left_eq_self (fun x => f (x * (θ a)⁻¹)) a, integral_mul_right_eq_self]

omit [IsTopologicalGroup H] [BorelSpace H] [ν.IsHaarMeasure] [ν.IsMulRightInvariant] in
private theorem equivariant (hp : IsTwistedPush μ ν θ ι V P)
    (a : G) (u : SchwartzBruhat G) (b : SchwartzBruhat H) :
    P (pullback (Homeomorph.mulLeft a) u) b = pullback (twistedTranslation θ a) (P u b) := by
  apply RenardUniformDensity.testDensity_injective μ
  ext k
  rw [testDensity_apply, testDensity_apply, hp]
  let k' := pullback (twistedTranslation θ a⁻¹) k
  have h : (∫ x, pullback (twistedTranslation θ a) (P u b) x * k x ∂μ) =
      ∫ x, P u b x * k' x ∂μ := by
    rw [← integral_twist θ a (fun x => P u b x * k' x)]
    apply integral_congr_ae
    filter_upwards with x
    change P u b (a * x * (θ a)⁻¹) * k x =
      P u b (a * x * (θ a)⁻¹) * k (a⁻¹ * (a * x * (θ a)⁻¹) * (θ a⁻¹)⁻¹)
    simp [mul_assoc]
  rw [h, hp, ← integral_mul_left_eq_self
    (fun g => u g * ∫ m, V.indicator (fun y => b y * k' (g * ι y * (θ g)⁻¹)) m ∂ν) a]
  apply integral_congr_ae
  filter_upwards with g
  change u (a * g) * _ = _
  congr 1
  apply integral_congr_ae
  filter_upwards with m
  by_cases hm : m ∈ V
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    change b m * k (g * ι m * (θ g)⁻¹) =
      b m * k (a⁻¹ * (a * g * ι m * (θ (a * g))⁻¹) * (θ a⁻¹)⁻¹)
    simp [mul_assoc]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]

private theorem conjugate (hp : IsTwistedPush μ ν θ ι V P)
    (hι : ∀ m, θ (ι m) = ι m) (hV : ∀ h m : H, h * m * h⁻¹ ∈ V ↔ m ∈ V)
    (h : H) (u : SchwartzBruhat G) (b : SchwartzBruhat H) :
    P u (pullback (conjugationHomeomorph h) b) = P (pullback (Homeomorph.mulRight (ι h)) u) b := by
  apply RenardUniformDensity.testDensity_injective μ
  ext k
  rw [testDensity_apply, testDensity_apply, hp, hp,
    ← integral_mul_right_eq_self (fun g => u g * ∫ m, V.indicator
      (fun y => pullback (conjugationHomeomorph h) b y * k (g * ι y * (θ g)⁻¹)) m ∂ν) (ι h)]
  apply integral_congr_ae
  filter_upwards with g
  change _ = u (g * ι h) * _
  congr 1
  rw [← integral_twist (μ := ν) (1 : MulAut H) h
    (fun m => V.indicator (fun y => b y * k (g * ι y * (θ g)⁻¹)) m)]
  apply integral_congr_ae
  filter_upwards with m
  change _ = V.indicator (fun y => b y * k (g * ι y * (θ g)⁻¹)) (h * m * h⁻¹)
  by_cases hm : m ∈ V
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((hV h m).mpr hm)]
    change b (h * m * h⁻¹) * _ = _
    simp [mul_assoc, hι]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt (hV h m).mp hm)]

end TwistedPush
open TwistedPush

theorem twistedPush : TwistedPushStatement.{g,h} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ μ _ _ ν _ _ θ ι V P _ _ hι _ hV hp u v b b' a f d hu hv hf hb
  by_contra hn
  obtain ⟨D, hne, hD⟩ := Submodule.exists_le_ker_of_notMem hn
  have hInv (a : G) (t : SchwartzBruhat G) : D (pullback (twistedTranslation θ a) t) = D t := by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
    apply hD
    apply Submodule.subset_span
    exact ⟨a, twistedTranslation θ a, t, (measurePreserving_mul_right μ (θ a)⁻¹).comp
      (measurePreserving_mul_left μ a), fun _ => rfl, rfl⟩
  let E : Distribution H := D.comp (P u)
  have hfactor (t : SchwartzBruhat G) (w : SchwartzBruhat H) : D (P t w) = ofMeasure μ t * E w := by
    let T := D.comp (P.flip w)
    have hT : IsLeftInvariant T := by
      intro g
      rw [GroupAction.leftDistributions_eq_pushforward]
      ext z
      change D (P (pullback (Homeomorph.mulLeft g) z) w) = D (P z w)
      rw [equivariant hp, hInv]
    obtain ⟨c, hc, _⟩ := (RenardHaar.measureHaarBridge G μ).2.2 T hT
    change T t = ofMeasure μ t * T u
    rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, hu, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have hE : E.IsConjugationInvariant := by
    apply (isConjugationInvariant_iff E).mpr
    intro h w
    change D (P u (pullback (conjugationHomeomorph h) w)) = E w
    rw [conjugate hp hι hV, hfactor]
    have hz : ofMeasure μ (pullback (Homeomorph.mulRight (ι h)) u) = 1 :=
      (integral_mul_right_eq_self (μ := μ) (u : G → ℂ) (ι h)).trans hu
    rw [hz, one_mul]
  have hval := hfactor v b'
  rw [hf, hInv, hb E hE] at hval
  apply hne
  rw [map_sub, map_smul, smul_eq_mul, hval, ← mul_assoc, hv, one_mul]
  exact sub_self _

end Langlands.Endoscopy.Generic
