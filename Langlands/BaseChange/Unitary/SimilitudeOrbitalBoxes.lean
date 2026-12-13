import Langlands.BaseChange.Unitary.SimilitudeOrbitalWeights
import Langlands.BaseChange.Unitary.SimilitudeFibreDescent
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Prescribing twisted orbital integrals on disjoint sections -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {X I : Type} [Group X] {θ : X →* X}

/-- The part of the twisted saturation of `B` swept out by conjugators in `K`. -/
def twistedBox (θ : X →* X) (K B : Set X) : Set X :=
  {y | ∃ b ∈ B, ∃ a ∈ K, twistedConj θ a b = y}

private theorem conjugate_of_meeting {x y a k : X}
    (h : twistedConj θ k y = twistedConj θ a x) : IsTwistedConjugate ⊤ θ x y := by
  have h₁ : IsTwistedConjugate ⊤ θ x (twistedConj θ a x) := ⟨a, trivial, rfl⟩
  have h₂ : IsTwistedConjugate ⊤ θ y (twistedConj θ a x) := ⟨k, trivial, h⟩
  exact h₁.trans h₂.symm

private theorem box_mem_iff {x : X} {K B : Set X} (hx : x ∈ B)
    (hsep : ∀ y ∈ B, IsTwistedConjugate ⊤ θ x y → x = y)
    {C : Subgroup X} (hC : twistedCentralizer θ x = C) (a : X) :
    twistedConj θ a x ∈ twistedBox θ K B ↔ leftQuotientMap C a ∈ leftQuotientMap C '' K := by
  subst C
  constructor
  · rintro ⟨y, hy, k, hk, he⟩
    obtain rfl := hsep y hy (conjugate_of_meeting he)
    refine ⟨k, hk, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    simpa only [div_eq_mul_inv] using div_mem_twistedCentralizer_of_eq he.symm
  · rintro ⟨k, hk, he⟩
    exact ⟨x, hx, k, hk, congrArg (twistedOrbitFunction θ x id) he⟩

variable [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  {μ : Measure X} {m : SimilitudeLocalOrbitalMeasures θ μ}

/-- Each represented orbit has the prescribed value. Every other orbit has value zero. -/
theorem exists_similitudeBoxTest [Finite I] (hm : m.Normalized) (hθ : Continuous θ)
    (K B : I → Set X) (hb : ∀ i, (B i).Nonempty)
    (hc : ∀ i, IsCompact (K i)) (ho : ∀ i, IsOpen (K i)) (hne : ∀ i, (K i).Nonempty)
    (hbc : ∀ i, IsCompact (twistedBox θ (K i) (B i)))
    (hbo : ∀ i, IsOpen (twistedBox θ (K i) (B i)))
    (hl : ∀ i, ∀ x ∈ B i, HasLargestCompactOpenSubgroup (twistedCentralizer θ x))
    (heq : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, twistedCentralizer θ x = twistedCentralizer θ y)
    (hsep : ∀ i j, ∀ x ∈ B i, ∀ y ∈ B j, IsTwistedConjugate ⊤ θ x y → i = j ∧ x = y)
    (z : ℂ) : ∃ f : SchwartzBruhat X, tsupport f ⊆ ⋃ i, twistedBox θ (K i) (B i) ∧
      (∀ i, ∀ x ∈ B i, ∀ y, IsTwistedConjugate ⊤ θ x y → m.value f y = z) ∧
      (∀ y, (∀ i, ∀ x ∈ B i, ¬ IsTwistedConjugate ⊤ θ x y) → m.value f y = 0) := by
  classical
  let := Fintype.ofFinite I
  choose b hb' using hb
  choose w hw using fun i => exists_similitudeOrbitalWeight hm hθ (hl i _ (hb' i))
    (hc i) (ho i) (hne i) z
  let U i := twistedBox θ (K i) (B i)
  let g (i : I) := (U i).indicator (fun _ => w i)
  have hg (i : I) : IsLocallyConstant (g i) :=
    ((LocallyConstant.const X (w i)).indicator ⟨(hbc i).isClosed, hbo i⟩).isLocallyConstant
  have hsum (s : Finset I) : IsLocallyConstant (fun x => ∑ i ∈ s, g i x) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact (LocallyConstant.const X (0 : ℂ)).isLocallyConstant
    | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hg i).add ih
  let f (x : X) := ∑ i, g i x
  have hU : IsCompact (⋃ i, U i) := isCompact_iUnion hbc
  have hz (x : X) (hx : x ∉ ⋃ i, U i) : f x = 0 :=
    Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)) _
  refine ⟨⟨f, hsum _, HasCompactSupport.intro hU hz⟩, ?_, ?_, ?_⟩
  · exact closure_minimal (fun x hx => by_contra fun hn => hx (hz x hn)) hU.isClosed
  · intro i x hx y hxy
    rw [hm.value_conj hθ (hl i x hx) hxy]
    have he := heq i x hx _ (hb' i)
    apply hw i x he f
    intro a
    unfold f
    rw [Finset.sum_eq_single i]
    · have hiff := box_mem_iff (K := K i) hx (fun y hy h => (hsep i i x hx y hy h).2) he a
      unfold g U
      simp only [Set.indicator, hiff]
    · intro j _ hji
      apply Set.indicator_of_notMem
      rintro ⟨u, hu, k, _, hk⟩
      exact hji (hsep i j x hx u hu (conjugate_of_meeting hk)).1.symm
    · simp
  · intro y hy
    apply m.value_zero f y
    intro a
    apply hz
    intro ha
    obtain ⟨i, x, hx, k, _, hk⟩ := Set.mem_iUnion.mp ha
    exact hy i x hx (conjugate_of_meeting hk).symm

end Langlands.BaseChange.Unitary
