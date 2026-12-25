import Langlands.Stabilization.Local.HeightCutoff
import Langlands.Stabilization.Local.SpectralMeasureProof

/-! # Recovery of the height slices of a twisted trace

The theorem `heightCutoff` proves `HeightCutoffStatement`: the Fourier coefficient
identity of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.7 (1), and the criterion by imaginary twists for a single height
used in the proof of VIII.1.4 (5). -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Spectral
open BaseChange HarmonicAnalysis

universe u v w

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {G : Type v} [Group G] [TopologicalSpace G] (H : Additive G →+ Λ)
    (hH : IsLocallyConstant fun g => H (Additive.ofMul g)) (o : Λ)

/-- The phases of lattice vectors multiply: `e_{-y}(μ) e_x(μ) = e_{x-y}(μ)`. -/
theorem phase_sub_height (x y : Λ) (μ : RealTorus Λ) :
    phase (-y) μ * phase x μ = phase (x - y) μ := by
  rw [sub_eq_neg_add]
  simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]

omit [Module ℝ E] in
/-- A single finite expansion works for all multipliers, and the indexing set
can be enlarged to contain any prescribed height. -/
theorem heightMultiply_expansion (f : SchwartzBruhat G) (y : Λ) :
    ∃ S : Finset Λ, y ∈ S ∧ ∀ b : Λ → ℂ,
      heightMultiply H hH o b f = ∑ x ∈ S, b x •
        heightMultiply H hH o (fun z => if z = x then 1 else 0) f := by
  let K := tsupport (f : G → ℂ)
  let L : G → Λ := fun g => o + H (Additive.ofMul g)
  have hL : IsLocallyConstant L := hH.comp (o + ·)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (SchwartzBruhat.hasCompactSupport f)
  have hfin : (L '' K).Finite := by
    rw [← Set.range_domRestrict]
    apply IsLocallyConstant.range_finite
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    exact (continuous_subtype_val.continuousAt (x := k)).eventually (hL.eventually_eq k)
  let S := insert y hfin.toFinset
  refine ⟨S, Finset.mem_insert_self _ _, fun b => ?_⟩
  apply Subtype.ext
  funext g
  rw [Submodule.coe_sum, Finset.sum_apply]
  change b (L g) * f g = ∑ x ∈ S, b x * ((if L g = x then 1 else 0) * f g)
  by_cases hg : f g = 0
  · simp [hg]
  have hmem : L g ∈ S := Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr
    ⟨g, subset_tsupport _ hg, rfl⟩)
  rw [Finset.sum_eq_single_of_mem (L g) hmem]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Include the phase of the origin in the intertwining operator. -/
theorem imaginaryTrace_eq_heightMultiply (dg : Measure G) [dg.IsHaarMeasure]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (μ : RealTorus Λ) (f : SchwartzBruhat G) :
    imaginaryTrace H hH o dg ρ hρ A μ f =
      twistedDistribution dg ρ hρ A (heightMultiply H hH o (fun x => phase x μ) f) := by
  have hop : IsOpen ((heightCharacter H μ).ker : Set G) :=
    hH {x | Units.mk0 (phase x μ) (Complex.exp_ne_zero _) = 1}
  rw [imaginaryTrace, twistedDistribution_smul,
    twistedDistribution_twist_eq_comp dg ρ hρ A _ hop, LinearMap.smul_apply,
    LinearMap.comp_apply, ← map_smul]
  apply congrArg (twistedDistribution dg ρ hρ A)
  apply Subtype.ext
  funext g
  change phase o μ * (phase (H (Additive.ofMul g)) μ * f g) =
    phase (o + H (Additive.ofMul g)) μ * f g
  simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul,
    Complex.exp_add, mul_assoc]

/-- Fourier recovery of the height slices of a twisted trace and the multiplier
criterion for a single height (MW VIII.1.7 (1) and VIII.1.4 (5)). -/
theorem heightCutoff : HeightCutoffStatement.{u,v,w} := by
  intro E _ _ Λ σ _ _ hΛ G _ _ _ _ _ _ _ _ H hH o dg _ V _ _ ρ hρ A f D T
  have : CompactSpace (RealTorus Λ) := hΛ.compact
  let C := fun x : Λ => D (heightMultiply H hH o (fun z => if z = x then 1 else 0) f)
  have hsum (y : Λ) : ∃ S : Finset Λ, y ∈ S ∧ ∀ b : Λ → ℂ,
      D (heightMultiply H hH o b f) = ∑ x ∈ S, b x * C x := by
    obtain ⟨S, hy, he⟩ := heightMultiply_expansion H hH o f y
    refine ⟨S, hy, fun b => ?_⟩
    rw [he b, map_sum]
    simp only [map_smul, smul_eq_mul, C]
  have ht (μ : RealTorus Λ) : T μ = D (heightMultiply H hH o (fun x => phase x μ) f) :=
    imaginaryTrace_eq_heightMultiply H hH o dg ρ hρ A μ f
  have hrec (y : Λ) : (∫ μ, phase (-y) μ * T μ ∂σ) = C y := by
    obtain ⟨S, hy, he⟩ := hsum y
    simp_rw [ht, he, Finset.mul_sum, ← mul_assoc, phase_sub_height]
    rw [integral_finsetSum _ (fun x _ =>
      ((phase_continuous (x - y)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const (C x))]
    simp_rw [integral_mul_const, integral_phase hΛ σ, sub_eq_zero]
    simp [hy]
  refine ⟨hrec, fun y => ⟨fun heig b => ?_, fun hb μ => (ht μ).trans (hb _)⟩⟩
  have hc (x : Λ) : C x = (if y = x then 1 else 0) * D f := by
    rw [← hrec]
    simp_rw [heig, ← mul_assoc, phase_sub_height, integral_mul_const,
      integral_phase hΛ σ, sub_eq_zero]
  obtain ⟨S, hy, he⟩ := hsum y
  rw [he b]
  simp [hc, hy]

end Langlands.Stabilization.Local.Spectral
