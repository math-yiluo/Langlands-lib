import Langlands.Endoscopy.TwistedAubert.NormalizedLine
import Langlands.Representation.NormalizedIntertwining.PresentationChamberUniqueness
import Langlands.Representation.Plancherel.RationalUnramifiedVectorCancellation

/-! # Intertwining compact operators by the convergent integral -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.CompactVariation
open GeneralLinear NormalizedIntertwining HarmonicAnalysis Filter _root_.Topology
open Plancherel Plancherel.UnramifiedOperatorFamily
universe u v w
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {B C : BlockShape n}

/-- The polynomial comparison on the compact model also holds along a single line.
The target vector space need not carry a topology. -/
theorem eq_on_line {ι : Type} [Fintype ι] {V : Type w} [AddCommGroup V] [Module ℂ V]
    {f g : ParameterCharacter T ι → V}
    (hf : letI := T.topology; IsPolynomialOn Set.univ (fun χ => f χ.val))
    (hg : letI := T.topology; IsPolynomialOn Set.univ (fun χ => g χ.val))
    (d : ι → ℂ) {z₀ : ℂ} (he : ∀ᶠ z in 𝓝 z₀,
      f (parameterPoint T (z • d)) = g (parameterPoint T (z • d))) (z : ℂ) :
    f (parameterPoint T (z • d)) = g (parameterPoint T (z • d)) := by
  let := T.topology
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  obtain ⟨a,ha⟩ := (isPolynomialOn_scalar_iff _).mp (hf.linearMap ℓ)
  obtain ⟨b,hb⟩ := (isPolynomialOn_scalar_iff _).mp (hg.linearMap ℓ)
  have h₁ (y : ℂ) : ℓ (f (parameterPoint T (y • d))) = regularEval T a (y • d) :=
    ha ⟨_, Set.mem_univ _⟩
  have h₂ (y : ℂ) : ℓ (g (parameterPoint T (y • d))) = regularEval T b (y • d) :=
    hb ⟨_, Set.mem_univ _⟩
  have hn (q : RegularFunction T ι) :
      AnalyticOnNhd ℂ (fun y : ℂ => regularEval T q (y • d)) Set.univ := by
    intro y _
    have hl : AnalyticAt ℂ (fun t : ℂ => t • d) y := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp (f := fun t : ℂ => t • d)
      (analyticOnNhd_regularEval T q (y • d) (Set.mem_univ _)) hl
  have hloc : (fun y : ℂ => regularEval T a (y • d)) =ᶠ[𝓝 z₀]
      fun y => regularEval T b (y • d) := by
    filter_upwards [he] with y hy
    exact (h₁ y).symm.trans ((congrArg ℓ hy).trans (h₂ y))
  rw [map_sub,h₁,h₂,sub_eq_zero]
  exact congrFun ((hn a).eq_of_eventuallyEq (hn b) hloc) z

variable {σ : Equiv.Perm (Fin B.length)} {d : Fin B.length → ℂ}

theorem Separates.meets_chamber (hd : Separates σ d) (c : ℝ) :
    ∃ z₀ : ℂ, ∀ᶠ z in 𝓝 z₀, z • d ∈ convergenceChamber σ c := by
  obtain ⟨M,hM,hc⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_gt_atTop c)).exists
  refine ⟨(M : ℂ), (continuous_id.smul continuous_const :
      Continuous (fun z : ℂ => z • d)).continuousAt.eventually
      ((isOpen_convergenceChamber σ c).eventually_mem ?_)⟩
  intro ij hij
  change c < ((M : ℂ) * d ij.1 - (M : ℂ) * d ij.2).re
  rw [← mul_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact hc.trans_le (le_mul_of_one_le_right hM.le (hd ij hij))

theorem fixedMap_smul {ρ : Blocks.{u,v} T B} {τ : Blocks.{u,v} T C}
    {s : Fin B.length → ℂ} {t : Fin C.length → ℂ} (A : InducedMap T B ρ s τ t)
    (c : ℂ) (x : induced T B ρ 0) : fixedMap (c • A) x = c • fixedMap A x := by
  change extendParameterEquiv τ t 0 (c • A (extendParameterEquiv ρ 0 s x)) = _
  exact map_smul _ _ _

variable {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {a : Module.End ℂ (induced F.canonicalTopologicalData B π 0)}
    {b : Module.End ℂ (induced F.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) 0)}

set_option maxHeartbeats 1300000 in
/-- On the common convergence chamber a normalized numerator is a scalar
multiple of the compact form of the unnormalized integral. -/
theorem normalized_num_line (hd : Separates σ d)
    (h : letI := F.canonicalTopologicalData.topology
      letI : MeasurableSpace F.Carrier := borel _
      ∀ (z : ℂ) A, IsIntertwiningIntegral ν.val.measure σ π (z • d) A →
        ∀ x, fixedMap A (a x) = b (fixedMap A x))
    {P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation F ψ ν σ π P) (z : ℂ) (x : induced F.canonicalTopologicalData B π 0) :
    fixedMap (P.num (z • d)) (a x) = b (fixedMap (P.num (z • d)) x) := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel _
  obtain ⟨L,e,Q,hL,⟨c,hc⟩,he⟩ := hP
  obtain ⟨c',hc'⟩ := hL.exists_normalizingNumerator_ne_zero
  obtain ⟨z₀,hz₀⟩ := hd.meets_chamber (max c c')
  have hi (t : Fin B.length → ℂ) (y : induced F.canonicalTopologicalData B π 0) :
      P.fixedNumerator (parameterPoint F.canonicalTopologicalData t) y = fixedMap (P.num t) y :=
    P.fixedNumerator_parameterPoint t y
  rw [← hi,← hi]
  refine eq_on_line (f := fun χ => P.fixedNumerator χ (a x))
    (g := fun χ => b (P.fixedNumerator χ x)) (P.fixedNumerator_polynomial (a x))
    ((P.fixedNumerator_polynomial x).linearMap b) d (z₀ := z₀) ?_ z
  filter_upwards [hz₀] with y hy
  let t := y • d
  obtain ⟨hq,hA⟩ := hc t (fun ij hij => lt_of_le_of_lt (le_max_left _ _) (hy ij hij))
  have hl := hc' t (fun ij hij => lt_of_le_of_lt (le_max_right _ _) (hy ij hij))
  have hrel : P.num t = ((normalizingNumerator F.canonicalTopologicalData σ L t * Q.denAt t)⁻¹ *
      (P.denAt t * normalizingDenominator F.canonicalTopologicalData σ L e t) * Q.denAt t) •
      Q.value t := by
    rw [RationalFamily.value,smul_smul,mul_assoc _ (Q.denAt t), mul_inv_cancel₀ hq,
      mul_one,mul_smul,← he,inv_smul_smul₀ (mul_ne_zero hl hq)]
  change P.fixedNumerator (parameterPoint F.canonicalTopologicalData t) (a x) =
    b (P.fixedNumerator (parameterPoint F.canonicalTopologicalData t) x)
  rw [hi,hi,hrel,fixedMap_smul,fixedMap_smul,map_smul,h y _ hA]

set_option maxHeartbeats 1300000 in
/-- The compact intertwining identity at every normalized value on the line. -/
theorem normalized_of_integral (hd : Separates σ d)
    (h : letI := F.canonicalTopologicalData.topology
      letI : MeasurableSpace F.Carrier := borel _
      ∀ (z : ℂ) A, IsIntertwiningIntegral ν.val.measure σ π (z • d) A →
        ∀ x, fixedMap A (a x) = b (fixedMap A x))
    (z : ℂ) {A} (hA : IsNormalizedValue F ψ ν σ π (z • d) A)
    (x : induced F.canonicalTopologicalData B π 0) : fixedMap A (a x) = b (fixedMap A x) := by
  obtain ⟨P,hP,_,rfl⟩ := hA
  rw [RationalFamily.value,fixedMap_smul,fixedMap_smul,map_smul,normalized_num_line hd h hP]

end Langlands.Endoscopy.TwistedAubert.CompactVariation
