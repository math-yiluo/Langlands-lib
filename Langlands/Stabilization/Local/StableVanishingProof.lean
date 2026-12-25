import Langlands.Stabilization.Local.StableVanishing
import Langlands.Stabilization.Local.StableThetaProof

/-! # Passing chamber vanishing through stable subtraction -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem GMFamily Spectral Chamber Schwartz

universe u v w r t k z

variable {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Submodule ℝ E} {Λ : AddSubgroup a}

private theorem factor_regular (p : ↥Λ × ℂ) :
    (fun t : Torus Λ => monomial p.1 t - p.2) ∈ regular Λ := by
  have h : monomial p.1 ∈ regular Λ := Algebra.subset_adjoin ⟨p.1, rfl⟩
  exact (regular Λ).sub_mem h ((regular Λ).algebraMap_mem p.2)

private theorem divide {L K : List (↥Λ × ℂ)} (h : L.Sublist K) :
    ∃ d ∈ regular Λ, ∀ t, denominator K t = denominator L t * d t := by
  induction h with
  | slnil => exact ⟨1, one_mem _, fun t => (mul_one _).symm⟩
  | @cons L K p _ ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨_, (regular Λ).mul_mem (factor_regular p) hd, fun t => ?_⟩
    change (monomial p.1 t - p.2) * denominator K t =
      denominator L t * ((monomial p.1 t - p.2) * d t)
    rw [he, mul_left_comm]
  | @cons_cons L K p _ ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨d, hd, fun t => ?_⟩
    change (monomial p.1 t - p.2) * denominator K t =
      (monomial p.1 t - p.2) * denominator L t * d t
    rw [he, mul_assoc]

private theorem enlarge {L K : List (↥Λ × ℂ)} (h : L.Sublist K) {f : Torus Λ → ℂ}
    (hf : HasPolesIn L f) : HasPolesIn K f := by
  obtain ⟨d, hd, he⟩ := divide h
  obtain ⟨g, hg, hg'⟩ := hf
  refine ⟨_, (regular Λ).mul_mem hg hd, fun t ht => ?_⟩
  rw [he] at ht ⊢
  rw [← mul_assoc, hg' t (left_ne_zero_of_mul ht), Pi.mul_apply]

private theorem scale_poles {L : List (↥Λ × ℂ)} {f : Torus Λ → ℂ}
    (c : ℂ) (hf : HasPolesIn L f) : HasPolesIn L (c • f) := by
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨_, (regular Λ).smul_mem hg c, fun t ht => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, he t ht]

private theorem sub_sum_poles {L : List (↥Λ × ℂ)} {f : Torus Λ → ℂ}
    {I : Type r} [Fintype I] {g : I → Torus Λ → ℂ} (hf : HasPolesIn L f)
    (hg : ∀ i, HasPolesIn L (g i)) : HasPolesIn L (f - ∑ i, g i) := by
  obtain ⟨u, hu, eu⟩ := hf
  unfold HasPolesIn at hg
  choose v hv ev using hg
  refine ⟨_, (regular Λ).sub_mem hu ((regular Λ).sum_mem (t := Finset.univ)
    (f := v) (fun i _ => hv i)), fun t ht => ?_⟩
  simp only [Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_mul, eu t ht, fun i => ev i t ht]

variable [FiniteDimensional ℝ E]

private theorem scale_chamber {R : Finset E} (σ : Measure (RealTorus Λ))
    (ω : parabolics R a → a → ℝ) (ν : parabolics R a → (a →ₗ[ℝ] ℝ))
    (c : ℂ) (f : Torus Λ → ℂ) :
    chamberCoefficient σ ω ν (c • f) = c • chamberCoefficient σ ω ν f := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, chamberCoefficient, shifted, mul_assoc,
    integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem stableVanishing : StableVanishingStatement.{u,v,w,r,t,k,z} := by
  intro van ι A B W _ _ S V _ _ E _ _ _ a Λ full σ _ _ D tr base hb G
  induction G using (measure S.dim).wf.induction with
  | h G ih =>
    intro x
    let H := S.child G
    let y := fun s => S.nextInput G s x
    let U := fun s => tr (S.subtract base (H s) (y s))
    let F := fun s => S.coeff G s • U s
    let L := fun s => D.poles (H s) (y s)
    have hp : ∀ s, HasPolesIn (L s) (F s) := fun s =>
      scale_poles _ (ih (H s) (S.smaller G s) (y s)).1
    have eq : tr (S.subtract base G x) = tr (base G x) - ∑ s, F s := by
      rw [subtract_apply, map_sub, map_sum]
      simp only [map_smul, stable, LinearMap.comp_apply]
      rfl
    obtain ⟨hb₁, hb₂⟩ := hb G x
    constructor
    · rw [eq]
      exact sub_sum_poles hb₁ (fun s => enlarge (D.sublist G s x) (hp s))
    intro w ν hν
    have hzero := hb₂ w ν hν
    refine van a (D.symmetric G) full σ (D.weight G) (D.poles G x)
      (fun s => D.roots (H s)) (D.subset G) L (tr (base G x)) 0 (tr (S.subtract base G x))
      F w ν (D.partition G) (D.rays G x) hb₁ (fun s => ⟨D.symmetric (H s),
        fun _ h => (D.sublist G s x).subset h, D.rays (H s) (y s), hp s⟩) hν ?_ ?_ ?_ ?_ w ν hν
    · simp [hzero]
    · intro t
      simp [hzero]
    · intro t _
      rw [eq, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, sub_zero]
    · intro s w' ν' hν'
      have e := (ih (H s) (S.smaller G s) (y s)).2 w' ν' hν'
      rw [← D.restrict G s, scale_chamber, e, smul_zero]

end Langlands.Stabilization.Local.StableSystem
