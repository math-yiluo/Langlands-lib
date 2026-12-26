import Langlands.Stabilization.Local.EndoscopicSpectrum
import Langlands.Stabilization.Local.EndoscopicThetaProof
import Langlands.Stabilization.Local.SpectralMeasureProof

/-! # Stable subtraction and finite sums in spectral coordinates -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Schwartz Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r k l z m n

variable {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {κ : Type z} {coroot : κ → V}

theorem denominator_regular (L : List (↥Λ × ℂ)) : denominator L ∈ regular Λ := by
  induction L with
  | nil => exact one_mem _
  | cons p L ih =>
    have h : monomial p.1 ∈ regular Λ := Algebra.subset_adjoin ⟨p.1, rfl⟩
    exact (regular Λ).mul_mem ((regular Λ).sub_mem h ((regular Λ).algebraMap_mem p.2)) ih

theorem rational_add {F G : Torus Λ → ℂ} (hF : IsCorootRational coroot F)
    (hG : IsCorootRational coroot G) : IsCorootRational coroot (F + G) := by
  obtain ⟨L, hl, f, hf, he⟩ := hF
  obtain ⟨K, hk, g, hg, hd⟩ := hG
  refine ⟨L ++ K, fun p hp => (List.mem_append.mp hp).elim (hl p) (hk p), _,
    (regular Λ).add_mem ((regular Λ).mul_mem hf (denominator_regular K))
      ((regular Λ).mul_mem hg (denominator_regular L)), fun t ht => ?_⟩
  have eq : denominator (L ++ K) t = denominator L t * denominator K t := by
    simp only [denominator, List.map_append, List.prod_append]
  rw [eq] at ht ⊢
  simp only [Pi.add_apply, Pi.mul_apply, add_mul, ← mul_assoc,
    he t (left_ne_zero_of_mul ht)]
  rw [mul_right_comm (G t), hd t (right_ne_zero_of_mul ht)]

theorem rapid_summable (fourier : FourierSeriesStatement.{z}) (h : FullLattice Λ)
    {c : Λ → ℂ} (hc : RapidlyDecreasing c) (t : RealTorus Λ) :
    Summable fun x => phase x t * c x := by
  obtain ⟨σ, ⟨hσ, hσ'⟩, _⟩ := (spectralMeasure Λ h).2.2.1
  exact ((fourier Λ h σ).1 c hc).1 t

theorem Good.add (fourier : FourierSeriesStatement.{z}) (h : FullLattice Λ)
    {c d : Λ → ℂ} (hc : Good coroot c) (hd : Good coroot d) : Good coroot (c + d) := by
  obtain ⟨hc, F, hF, he⟩ := hc
  obtain ⟨hd, G, hG, hg⟩ := hd
  constructor
  · intro l N
    obtain ⟨C, hC⟩ := hc l N
    obtain ⟨D, hD⟩ := hd l N
    refine ⟨C + D, fun x => ?_⟩
    calc
      _ ≤ |l x| ^ N * (‖c x‖ + ‖d x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ C + D := by rw [mul_add]; exact add_le_add (hC x) (hD x)
  refine ⟨F + G, rational_add hF hG, funext fun t => ?_⟩
  change series (c + d) t = imaginaryRestriction F t + imaginaryRestriction G t
  rw [← he, ← hg]
  simp only [series, Pi.add_apply, mul_add]
  exact (rapid_summable fourier h hc t).tsum_add (rapid_summable fourier h hd t)

theorem Good.smul {c : Λ → ℂ} (hc : Good coroot c) (a : ℂ) : Good coroot (a • c) := by
  obtain ⟨hc, F, ⟨L, hl, g, hg, he⟩, hF⟩ := hc
  constructor
  · intro l N
    obtain ⟨C, hC⟩ := hc l N
    refine ⟨‖a‖ * C, fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  refine ⟨a • F, ⟨L, hl, _, (regular Λ).smul_mem hg a, fun t ht => ?_⟩, funext fun t => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, he t ht]
  change series (a • c) t = a * imaginaryRestriction F t
  rw [← hF]
  simp only [series, Pi.smul_apply, smul_eq_mul, mul_left_comm (phase _ t) a, tsum_mul_left]

/-- The sequences satisfying `Good` form a complex submodule; summability of the
Fourier series of a sum uses the premise `FourierSeriesStatement`. -/
def sequences (fourier : FourierSeriesStatement.{z}) (h : FullLattice Λ) (coroot : κ → V) :
    Submodule ℂ (Λ → ℂ) where
  carrier := {c | Good coroot c}
  add_mem' := Good.add fourier h
  smul_mem' a _ hc := Good.smul hc a
  zero_mem' := by
    refine ⟨fun l N => ⟨0, fun x => by simp⟩, 0, ⟨[], by simp [OnCorootRays], 0,
      zero_mem _, fun t _ => by simp⟩, funext fun t => ?_⟩
    simp [series, imaginaryRestriction]

variable {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {D : HeightChart M Λ} {j : Type n}
    {O : OrbitalChart D j} {π : Set (O.compact.Q →ₗ[ℂ] ℂ)} {q : O.almost.Q}

theorem has_iff : HasSpectrum O coroot π q ↔ ∀ T ∈ π, Good coroot (classCoefficient O T q) :=
  ⟨fun h T ht => ⟨h.1 T ht, h.2 T ht⟩, fun h => ⟨fun T ht => (h T ht).1, fun T ht => (h T ht).2⟩⟩

theorem linear (fourier : FourierSeriesStatement.{z}) : LinearStatement.{z,m,n} := by
  intro V _ _ Λ h κ coroot
  let U := sequences fourier h coroot
  refine ⟨⟨U, fun _ => Iff.rfl⟩, ?_⟩
  intro M _ _ _ _ _ _ D j O π
  let e (T : O.compact.Q →ₗ[ℂ] ℂ) : O.almost.Q →ₗ[ℂ] (Λ → ℂ) :=
    LinearMap.pi fun x => T.comp (O.component x)
  constructor
  · refine ⟨⨅ T ∈ π, U.comap (e T), fun q => ?_⟩
    simp only [Submodule.mem_iInf, Submodule.mem_comap, has_iff]
    rfl
  intro q hq
  let d : (O.compact.Q →ₗ[ℂ] ℂ) →ₗ[ℂ] (Λ → ℂ) :=
    LinearMap.pi fun x => LinearMap.applyₗ (O.component x q)
  have hs : Submodule.span ℂ π ≤ U.comap d := Submodule.span_le.mpr fun T ht =>
    has_iff.mp hq T ht
  exact has_iff.mpr fun _ ht => hs ht

theorem first (lin : LinearStatement.{z,m,n}) : FirstStatement.{u,v,w,r,k,l,z,m,n} := by
  intro V _ _ Λ h κ coroot M _ _ _ _ _ _ D j O π ι A B W _ _ S base hb
  obtain ⟨U, hu⟩ := ((lin h coroot).2 O π).1
  have sub : ∀ G x, S.subtract base G x ∈ U := by
    intro G
    induction G using (measure S.dim).wf.induction with
    | h G ih =>
      intro x
      rw [S.subtract_apply]
      exact U.sub_mem ((hu _).mpr (hb G x)) (U.sum_mem fun s _ => U.smul_mem _
        (ih _ (S.smaller G s) (S.lift (S.child G s) (S.transfer G s x))))
  have st : ∀ G x, S.stable base G x ∈ U := fun G x => sub G (S.lift G x)
  refine ⟨fun G x => (hu _).mp (sub G x), fun G x => (hu _).mp (st G x), ?_, ?_⟩
  · intro G x
    rw [EndoscopicFamily.principal_eq]
    exact hb G x
  intro C F x
  rw [F.theta_apply]
  exact (hu _).mp (U.sum_mem fun s _ => U.smul_mem _ (st _ _))

theorem endoscopicSpectrum : EndoscopicSpectrumStatement.{u,v,w,r,k,l,z,m,n} :=
  fun fourier => ⟨linear fourier, first (linear fourier)⟩

end Langlands.Stabilization.Local.EndoscopicSpectrum
