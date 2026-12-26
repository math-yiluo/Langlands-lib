import Langlands.Stabilization.Local.EndoscopicVanishing
import Langlands.Stabilization.Local.ShiftedPeriodsProof
import Langlands.Stabilization.Local.ChamberInversionProof

/-! # Chamber sums under restriction, linear combination and change of lattice

The property `Vanishes` is closed under finite linear combinations. The chamber
restriction formula transfers it from the symmetric subsets of roots of the
stable summands to all roots, and the comparison of shifted coefficients on the
two height lattices transfers it from each stable lattice to the ordinary one. -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Chamber Schwartz GMFamily LatticeDescent

universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R S : Finset E} {a : Submodule ℝ E} {Λ Γ : AddSubgroup a}
  {σ : Measure (RealTorus Λ)} {ω : parabolics R a → a → ℝ} {F G : Torus Λ → ℂ}

/-! ### Closure under linear combinations -/

omit [FiniteDimensional ℝ E] in
private theorem shift_int (full : FullLattice Λ) [σ.IsAddHaarMeasure]
    {w ν : a →ₗ[ℝ] ℝ} {L : List (↥Λ × ℂ)} (hf : HasPolesIn L F)
    (hd : DeepShift w ν L) (x : Λ) :
    Integrable (fun t => F (contour ν t) * monomial (-x) (contour ν t)) σ := by
  obtain ⟨g,hg,he⟩ := hf
  have := full.compact
  exact ((rational_contour hg he hd).mul (regular_contour ν (show monomial (-x) ∈ regular Λ
    from Algebra.subset_adjoin ⟨-x,rfl⟩))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem Vanishes.add (full : FullLattice Λ) [σ.IsAddHaarMeasure]
    (hF : Vanishes σ ω F) (hG : Vanishes σ ω G) : Vanishes σ ω (F+G) := by
  obtain ⟨L,hl,hf,vf⟩ := hF
  obtain ⟨K,hk,hg,vg⟩ := hG
  refine ⟨L ++ K, fun p hp => (List.mem_append.mp hp).elim (hl p) (hk p), ?_, ?_⟩
  · obtain ⟨f,hf,ef⟩ := hf
    obtain ⟨g,hg,eg⟩ := hg
    refine ⟨_, (regular Λ).add_mem ((regular Λ).mul_mem hf (denominator_regular K))
      ((regular Λ).mul_mem hg (denominator_regular L)), fun t ht => ?_⟩
    have eq : denominator (L ++ K) t = denominator L t * denominator K t := by
      simp only [denominator, List.map_append, List.prod_append]
    rw [eq] at ht ⊢
    simp only [Pi.add_apply, Pi.mul_apply, add_mul, ← mul_assoc, ef t (left_ne_zero_of_mul ht)]
    rw [mul_right_comm (G t), eg t (right_ne_zero_of_mul ht)]
  intro w ν h
  have hL : IsDeep w ν L := fun P => ⟨(h P).1,
    fun p hp => (h P).2 p (List.mem_append.mpr (Or.inl hp))⟩
  have hK : IsDeep w ν K := fun P => ⟨(h P).1,
    fun p hp => (h P).2 p (List.mem_append.mpr (Or.inr hp))⟩
  suffices chamberCoefficient σ ω ν (F+G) =
      chamberCoefficient σ ω ν F + chamberCoefficient σ ω ν G by
    rw [this, vf w ν hL, vg w ν hK, add_zero]
  funext x
  simp only [chamberCoefficient, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  simp only [shifted, Pi.add_apply, add_mul]
  rw [integral_add (shift_int full hf (hL P).2 x) (shift_int full hg (hK P).2 x), mul_add]

private theorem Vanishes.smul (hF : Vanishes σ ω F) (c : ℂ) : Vanishes σ ω (c • F) := by
  obtain ⟨L,hl,⟨f,hf,ef⟩,vf⟩ := hF
  refine ⟨L,hl,⟨_,(regular Λ).smul_mem hf c,fun t ht => ?_⟩,?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ef _ ht]
  intro w ν h
  suffices chamberCoefficient σ ω ν (c • F) = c • chamberCoefficient σ ω ν F by
    rw [this, vf w ν h, smul_zero]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, chamberCoefficient, shifted, mul_assoc,
    integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem vanishes_sum (full : FullLattice Λ) [σ.IsAddHaarMeasure]
    {I : Type v} [Fintype I] {f : I → Torus Λ → ℂ} (hf : ∀ i, Vanishes σ ω (f i)) :
    Vanishes σ ω (∑ i, f i) := by
  apply Finset.sum_induction _ (Vanishes σ ω) (fun _ _ => Vanishes.add full) _ (fun i _ => hf i)
  refine ⟨[], by simp [OnCorootRays], ⟨0, zero_mem _, by simp⟩, ?_⟩
  intro w ν _
  funext x
  simp [chamberCoefficient, shifted]

/-! ### The first maps -/

/-- Vanishing for each stable summand with restricted weights gives vanishing
for every linear combination of the summands. -/
theorem firstVanishing (restrict : ChamberRestrictionStatement.{u}) :
    FirstVanishingStatement.{u,v} := by
  intro E _ _ _ R a Γ full τ _ _ ω I _ S h d F neg van
  apply vanishes_sum full
  intro i
  apply Vanishes.smul
  obtain ⟨L,hl,hf,hv⟩ := van i
  refine ⟨L,?_,hf,?_⟩
  · intro p hp
    obtain ⟨hn,r,s,hs,he⟩ := hl p hp
    exact ⟨hn,⟨r.val,h i r.property⟩,s,hs,he⟩
  intro w ν hd
  obtain ⟨dir,deep⟩ := chamberInversion a (neg i)
  choose w' hw' using dir
  choose t ht using fun P => ((deep L hl).1 P (w' P) (hw' P)).exists
  let ν' := fun P => t P • w' P
  have hd' : IsDeep w' ν' L := fun P => ⟨hw' P, ht P⟩
  rw [restrict a (h i) (neg i) full τ ω L (F i) w ν w' ν' hl hf hd hd', hv w' ν' hd']

/-! ### Change of lattice and the sum over elliptic data -/

/-- A sequence supported in both lattices whose stable series continues with the
vanishing property has an ordinary series with the same property. -/
private theorem descend_vanishing (full : FullLattice Λ) (src : FullLattice Γ)
    (hm : Multiples Γ Λ) (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (τ : Measure (RealTorus Γ)) [τ.IsAddHaarMeasure] [IsProbabilityMeasure τ]
    {c : a → ℂ} (hΛ : ∀ x ∉ Λ, c x = 0) (hΓ : ∀ x ∉ Γ, c x = 0)
    {f : Torus Γ → ℂ} (hs : series (fun x : Γ => c x) = imaginaryRestriction f)
    (hv : Vanishes τ ω f) :
    ∃ F, series (fun x : Λ => c x) = imaginaryRestriction F ∧ Vanishes σ ω F := by
  obtain ⟨L,hl,hf,vf⟩ := hv
  have he : ∀ μ, series (fun x : Λ => c x) (QuotientAddGroup.mk μ) = lift f (imag μ) := by
    intro μ
    rw [series_ambient hΛ, ← series_ambient hΓ, hs, imaginaryRestriction, contour_zero_mk]
    rfl
  obtain ⟨K,F,hk,hF,hp,hd,eq⟩ := shiftedPeriods full src hm _ L f _ hl hf he
  refine ⟨F,hF,K,hk,hp,?_⟩
  intro w ν h
  have hL : IsDeep w ν L := fun P => ⟨(h P).1, hd _ _ (h P).2⟩
  funext x
  by_cases hx : x.val ∈ Γ
  · have e := congrFun (vf w ν hL) ⟨x.val,hx⟩
    simp only [chamberCoefficient, fun P => eq σ τ (w P) (ν P) (h P).2 x, dite_eq_left hx]
    exact e
  simp only [chamberCoefficient, fun P => eq σ τ (w P) (ν P) (h P).2 x,
    dite_eq_right hx, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- Descent of each stable term to the ordinary lattice and summation over the
elliptic data. -/
theorem assemblyVanishing (fourier : FourierSeriesStatement.{u}) :
    AssemblyVanishingStatement.{u,v} := by
  intro E _ _ _ R a Λ full σ _ _ ω I _ Γ src hm τ _ _ T c hT hΛ hΓ rapid van
  let b (i : I) (x : Λ) := c i x
  have aux (i : I) : ∃ F, series (b i) = imaginaryRestriction F ∧ Vanishes σ ω F := by
    obtain ⟨f,hs,hv⟩ := van i
    exact descend_vanishing full (src i) (hm i) σ (τ i) (hΛ i) (hΓ i) hs hv
  choose F hs hv using aux
  refine ⟨∑ i, F i, ?_, vanishes_sum full hv⟩
  have rd (i : I) : RapidlyDecreasing (b i) := by
    intro l N
    obtain ⟨C,hC⟩ := rapid i l N
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x.val ∈ Γ i
    · exact (hC ⟨x.val,hx⟩).trans (le_max_left _ _)
    simp [b,hΓ i _ hx]
  funext t
  calc
    _ = ∑ i, series (b i) t := by
      simp only [series, hT, Finset.mul_sum]
      exact Summable.tsum_finsetSum (f := fun i x => phase x t * b i x)
        (fun i _ => rapid_summable fourier full (rd i) t)
    _ = _ := by simp only [hs, imaginaryRestriction, Finset.sum_apply]

/-- The two implications of the vanishing of the endoscopic chamber sum. -/
theorem endoscopicVanishing : EndoscopicVanishingStatement.{u,v} :=
  ⟨firstVanishing, assemblyVanishing⟩

end Langlands.Stabilization.Local.EndoscopicSpectrum
