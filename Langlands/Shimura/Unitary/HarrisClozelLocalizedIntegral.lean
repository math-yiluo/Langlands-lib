import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Shimura.Unitary.HarrisClozelPadicNonvanishing

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
namespace Langlands.Shimura.ClozelPadicPlace.RegularSlice
open Langlands.QuotientIntegration Langlands.TraceFormula
attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {X : Type} [Group X] {Θ : Type} [FunLike Θ X X] [MonoidHomClass Θ X X]
  {θ : Θ} {ι : Type} [Fintype ι] {d : ι → X}

/-- A stable sum vanishes if the test vanishes on all the given orbits. -/
theorem sum_zero [TopologicalSpace X]
    (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer θ (d i))))
    {f : X → ℂ} (h : ∀ i x, f (twistedConj θ x (d i)) = 0) :
    ∑ i, twistedOrbitalIntegral θ (d i) (ν i) f = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : twistedOrbitFunction θ (d i) f = fun _ => 0 := by
    funext z
    induction z using Quotient.inductionOn with
    | h x => exact h i x
  rw [twistedOrbitalIntegral, he, integral_zero]

variable [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]

/-- If the test sees only one compact open orbit in the family, the full sum
is the integral on the compact open subgroup divided by the stabilizer mass. -/
theorem sum_mul_mass (hθ : Continuous (θ : X → X))
    (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer θ (d i))))
    (hd : Pairwise fun i j => ¬ IsTwistedConjugate ⊤ θ (d i) (d j))
    {i : ι} {g s : X} (hg : twistedConj θ g (d i) = s)
    {μ : Measure X} [μ.IsHaarMeasure] {τ : Measure (twistedCentralizer θ (d i))}
    [τ.IsMulRightInvariant] (hν : IsCompatible (twistedCentralizer θ (d i)) μ τ (ν i))
    {K : OpenSubgroup X} (hK : IsCompact (K : Set X))
    {f : X → ℂ} (hf : Continuous f)
    (hs : ∀ j x, f (twistedConj θ x (d j)) ≠ 0 →
      ∃ k ∈ K, twistedConj θ k s = twistedConj θ x (d j)) :
    ((τ {h | g⁻¹ * (h : X) * g ∈ K}).toReal : ℂ) *
      (∑ j, twistedOrbitalIntegral θ (d j) (ν j) f) =
        ∫ k in (K : Set X), f (twistedConj θ k s) ∂μ := by
  classical
  have hmatch (j : ι) (x : X) (hx : f (twistedConj θ x (d j)) ≠ 0) :
      ∃ k ∈ K, twistedConj θ (g * k * x⁻¹) (d i) = d j := by
    obtain ⟨k, hk, he⟩ := hs j x hx
    refine ⟨k, hk, ?_⟩
    rw [← twistedConj_mul, ← twistedConj_mul, hg, he, twistedConj_mul,
      mul_inv_cancel, twistedConj_one]
  rw [Finset.sum_eq_single i]
  · let H := twistedCentralizer θ (d i)
    let q := leftQuotientMap H
    let A := {x : X | g⁻¹ * x ∈ K}
    let C := (fun k : X => q (g * k)) '' (K : Set X)
    let F := twistedOrbitFunction θ (d i) f
    let t := A.indicator (fun x => F (q x))
    let c : ℂ := (τ {h | g⁻¹ * (h : X) * g ∈ K}).toReal
    have hAc : IsCompact A := (Homeomorph.mulLeft g⁻¹).isClosedEmbedding.isCompact_preimage hK
    have hAcl : IsClopen A := ⟨K.isClosed.preimage (continuous_const.mul continuous_id),
      K.isOpen.preimage (continuous_const.mul continuous_id)⟩
    have ht : Continuous t := hAcl.continuous_indicator
      (hf.comp ((continuous_inv.mul continuous_const).mul hθ))
    have hts : HasCompactSupport t :=
      HasCompactSupport.of_support_subset_isCompact hAc support_indicator_subset
    have hav : quotientAverage H τ t = fun z => c * F z := by
      funext z
      change quotientAverage (twistedCentralizer θ (d i)) τ
        ({x : X | g⁻¹ * x ∈ K}.indicator (fun x => F (leftQuotientMap _ x))) z = _
      rw [quotientAverage_compactOpen_leftCoset_pullback]
      change C.indicator (fun y => c * F y) z = c * F z
      by_cases hz : z ∈ C
      · exact indicator_of_mem hz _
      rw [indicator_of_notMem hz]
      suffices F z = 0 by rw [this, mul_zero]
      induction z using Quotient.inductionOn with
      | h x =>
        by_contra hn
        obtain ⟨k, hk, he⟩ := hmatch i x hn
        apply hz
        refine ⟨k, hk, Quotient.sound ?_⟩
        change QuotientGroup.rightRel H (g * k) x
        rw [QuotientGroup.rightRel_apply]
        simpa only [mul_inv_rev, inv_inv] using H.inv_mem (show g * k * x⁻¹ ∈ H from he)
    change c * (∫ z, F z ∂ν i) = _
    rw [← integral_const_mul, ← hav, hν.integral_formula t ht hts, ← integral_mul_left_eq_self t g]
    have heq : (fun k => t (g * k)) =
        (K : Set X).indicator (fun k => f (twistedConj θ k s)) := by
      funext k
      have he : F (q (g * k)) = f (twistedConj θ k s) := by
        change f (twistedConj θ (g * k) (d i)) = _
        rw [← twistedConj_mul, hg]
      simp only [t, A, indicator_apply, mem_ofPred_eq, inv_mul_cancel_left, he, SetLike.mem_coe]
    rw [heq, integral_indicator K.isOpen.measurableSet]
  · intro j _ hj
    have he : twistedOrbitFunction θ (d j) f = fun _ => 0 := by
      funext z
      induction z using Quotient.inductionOn with
      | h x =>
        by_contra hn
        obtain ⟨k, -, he⟩ := hmatch j x hn
        exact hd hj.symm ⟨_, Subgroup.mem_top _, he⟩
    rw [twistedOrbitalIntegral, he, integral_zero]
  · simp

omit [BorelSpace X] in
/-- The factor on the left of `sum_mul_mass` is nonzero. -/
theorem mass_ne_zero [T2Space X] (hθ : Continuous (θ : X → X)) {d : X}
    {τ : Measure (twistedCentralizer θ d)} [τ.IsHaarMeasure]
    {K : OpenSubgroup X} (hK : IsCompact (K : Set X)) (g : X) :
    ((τ {h | g⁻¹ * (h : X) * g ∈ K}).toReal : ℂ) ≠ 0 := by
  have hC : IsClosed (twistedCentralizer θ d : Set X) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul hθ) continuous_const
  have hO := isOpen_compactOpenOrbitStabilizer (twistedCentralizer θ d) K g
  have hA := isCompact_compactOpenOrbitStabilizer (twistedCentralizer θ d) hC K hK g
  have hpos := hO.measure_pos τ ⟨1, by simp⟩
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hpos.ne' (hA.measure_lt_top.ne)).ne'

section Transport

variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] {n : ℕ}
local notation "G" => GeneralLinear n E
variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

omit [TopologicalSpace E] [IsTopologicalRing E] [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)] in
theorem move_comm {a h g : G} (hh : Commute h a) : Commute (g⁻¹ * h * g) (g⁻¹ * a * g) := by
  simpa only [MulAut.conj_apply, inv_inv] using hh.map (MulAut.conj g⁻¹)

/-- Conjugators with the same effect on a regular element agree on its
commutant, so the measure transport can be evaluated with either one. -/
theorem transport_mass {H H' : Type} [MeasurableSpace H] [MeasurableSpace H']
    {i : H → G} {j : H' → G} (hi : Measurable i) (hj : Measurable j)
    {μ : Measure H} {ν : Measure H'} {a b : G}
    (hab : IsConjugateTransport i j a b μ ν)
    (hb : ∀ u v : G, Commute u b → Commute v b → Commute u v)
    (hi' : ∀ h, Commute (i h) a) {g w : G} (he : g⁻¹ * a * g = w⁻¹ * b * w)
    (K : OpenSubgroup G) :
    μ {h | g⁻¹ * i h * g ∈ K} = ν {h | w⁻¹ * j h * w ∈ K} := by
  obtain ⟨x, hx, hm⟩ := hab
  let S := {v : G | w⁻¹ * v * w ∈ K}
  have hs : MeasurableSet S :=
    (K.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)).measurableSet
  have heq := congrArg (fun m : Measure G => m S) hm
  have hxi : Measurable (fun h => x⁻¹ * i h * x) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable.comp hi
  rw [Measure.map_apply hxi hs,
    Measure.map_apply hj hs] at heq
  refine Eq.trans (congrArg μ ?_) heq
  ext h
  have hh : Commute (x⁻¹ * i h * x) b := hx ▸ move_comm (g := x) (hi' h)
  let z := x⁻¹ * g * w⁻¹
  have hz : z⁻¹ * b * z = b := by
    calc
      _ = w * (g⁻¹ * a * g) * w⁻¹ := by rw [← hx]; unfold z; group
      _ = _ := by rw [he]; group
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hz
  have hc := (hb _ z hh hz.symm).eq
  have he' : g⁻¹ * i h * g = w⁻¹ * (x⁻¹ * i h * x) * w := by
    calc
      _ = w⁻¹ * z⁻¹ * (x⁻¹ * i h * x * z) * w := by unfold z; group
      _ = _ := by rw [hc]; group
  change g⁻¹ * i h * g ∈ K ↔ w⁻¹ * (x⁻¹ * i h * x) * w ∈ K
  rw [he']

end Transport
end Langlands.Shimura.ClozelPadicPlace.RegularSlice
