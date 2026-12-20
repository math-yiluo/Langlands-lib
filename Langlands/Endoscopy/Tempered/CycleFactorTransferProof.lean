import Langlands.Endoscopy.Tempered.CycleFactorTransferStatement

/-!
# Proof of single-group transfer on a cycle

This file proves `CycleFactorTransferStatement`. On a pure tensor in the chart, the twisted
orbital integrals at the representatives are those of the ordered convolution at the ordered
products (`BaseChange.cyclicProductConvolutionOrbitalIntegral_eq`,
`BaseChange.integral_splitProductFiber`). Both factor sums are linear, by the integrability in
`LeviOrbitFamily`, so the matching extends over the span defining `CycleMatch`.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory _root_.Topology HarmonicAnalysis BaseChange TraceFormula QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe b m d a l e g

namespace CycleFactorTransfer

section Linear

/-- The orbit function of a sum is the sum of the orbit functions. -/
theorem twistedOrbitFunction_add {G : Type*} [Group G] (θ : G →* G) (δ : G) (f₁ f₂ : G → ℂ) :
    twistedOrbitFunction θ δ (f₁ + f₂) =
      twistedOrbitFunction θ δ f₁ + twistedOrbitFunction θ δ f₂ := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- The orbit function of a scalar multiple is the scalar multiple of the orbit function. -/
theorem twistedOrbitFunction_smul {G : Type*} [Group G] (θ : G →* G) (δ : G) (c : ℂ)
    (f : G → ℂ) :
    twistedOrbitFunction θ δ (c • f) = c • twistedOrbitFunction θ δ f := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- The orbit function of the zero function is zero. -/
theorem twistedOrbitFunction_zero {G : Type*} [Group G] (θ : G →* G) (δ : G) :
    twistedOrbitFunction θ δ (0 : G → ℂ) = 0 := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

variable {ι : Type b} [Fintype ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Γ : ι → Type a} {μ : ∀ i, Measure (H i)} {θ : ∀ i, H i →* H i}

/-- The weighted factor orbital sum vanishes on the zero test. -/
theorem factorSum_zero (L : LeviOrbitFamily.{b,m,d,a} Γ μ θ) (i : ι) (γ : Γ i) :
    L.factorSum i γ 0 = 0 := by
  refine Finset.sum_eq_zero fun r _ => ?_
  have h : twistedOrbitFunction (θ i) (L.point i γ r) ⇑(0 : SchwartzBruhat (H i)) = 0 :=
    twistedOrbitFunction_zero (θ i) (L.point i γ r)
  rw [twistedOrbitalIntegral, h]
  simp

/-- The weighted factor orbital sum is additive, by the integrability of the orbit functions
of test functions. -/
theorem factorSum_add (L : LeviOrbitFamily.{b,m,d,a} Γ μ θ) (i : ι) (γ : Γ i)
    (f₁ f₂ : SchwartzBruhat (H i)) :
    L.factorSum i γ (f₁ + f₂) = L.factorSum i γ f₁ + L.factorSum i γ f₂ := by
  rw [LeviOrbitFamily.factorSum, LeviOrbitFamily.factorSum, LeviOrbitFamily.factorSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : twistedOrbitFunction (θ i) (L.point i γ r) ⇑(f₁ + f₂) =
      twistedOrbitFunction (θ i) (L.point i γ r) ⇑f₁ +
        twistedOrbitFunction (θ i) (L.point i γ r) ⇑f₂ :=
    twistedOrbitFunction_add (θ i) (L.point i γ r) ⇑f₁ ⇑f₂
  rw [twistedOrbitalIntegral, twistedOrbitalIntegral, twistedOrbitalIntegral, h,
    integral_add' (L.integrable i γ r f₁) (L.integrable i γ r f₂), mul_add]

/-- The weighted factor orbital sum is homogeneous. -/
theorem factorSum_smul (L : LeviOrbitFamily.{b,m,d,a} Γ μ θ) (i : ι) (γ : Γ i) (c : ℂ)
    (f : SchwartzBruhat (H i)) :
    L.factorSum i γ (c • f) = c * L.factorSum i γ f := by
  rw [LeviOrbitFamily.factorSum, LeviOrbitFamily.factorSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : twistedOrbitFunction (θ i) (L.point i γ r) ⇑(c • f) =
      c • twistedOrbitFunction (θ i) (L.point i γ r) ⇑f :=
    twistedOrbitFunction_smul (θ i) (L.point i γ r) c ⇑f
  rw [twistedOrbitalIntegral, twistedOrbitalIntegral, h]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

end Linear

end CycleFactorTransfer

open CycleFactorTransfer in
/-- **Single-group transfer on a cycle** (`CycleFactorTransferStatement`). On a pure tensor
in the chart, each twisted orbital integral at a representative is the twisted orbital
integral of the ordered convolution at the ordered product of its coordinates; the weight
identity then turns the factor sum into the single-group sum, which the matching hypothesis
evaluates. Linearity of both factor sums extends this over the span defining `CycleMatch`,
and the pullback along the chart and its inverse cancel. -/
theorem cycleFactorTransfer : CycleFactorTransferStatement.{b,m,d,a,l,e,g} := by
  intro ι _ _ H _ _ _ _ _ _ Y _ _ _ _ _ _ Γ ν η κ O E i hη G _ _ _ _ _ _ _ _ _ μ _ θ hθ
    n α Single S hT f z hfz
  obtain ⟨shift, wrap, Z, Δ, hα, hdata, hmatch⟩ := hT
  let P := Hecke.TestFunction.pullback α.symm.toHomeomorph
  have hpure : ∀ (ψ : Fin (n + 1) → SchwartzBruhat G) (γ : Γ i),
      O.factorSum i γ (P.symm (SchwartzBruhat.piTensor ψ)) =
        ∑ r, Δ γ (List.ofFn (α (O.point i γ r))).prod *
          twistedOrbitalIntegral θ (List.ofFn (α (O.point i γ r))).prod (Z γ r).quotient
            ⇑(convolutionProduct μ ψ) := by
    intro ψ γ
    rw [LeviOrbitFamily.factorSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨hC, hZ, he, hOrbit, hw⟩ := hdata γ r
    rw [hw]
    congr 1
    have h := cyclicProductConvolutionOrbitalIntegral_eq α (η i) θ shift wrap (O.point i γ r)
      hη hθ hα (O.atPoint i γ r).compatible (Z γ r).compatible he hOrbit (fun j => ⇑(ψ j))
      (fun j => (ψ j).continuous) (fun j => (ψ j).hasCompactSupport)
    have hconv : splitFiberConvolution μ (fun j => ⇑(ψ j)) = ⇑(convolutionProduct μ ψ) :=
      funext fun y => integral_splitProductFiber μ ψ y
    rw [hconv] at h
    exact h
  have hall : ∀ p ∈ Submodule.span ℂ {p : SchwartzBruhat (Fin (n + 1) → G) × ℂ |
      ∃ ψ : Fin (n + 1) → SchwartzBruhat G,
        p.1 = SchwartzBruhat.piTensor ψ ∧ Single (convolutionProduct μ ψ) p.2},
      ∃ h : SchwartzBruhat (Y i),
        (∀ γ, O.factorSum i γ (P.symm p.1) = E.factorSum i γ h) ∧ S h = p.2 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨ψ, hp1, hS⟩ := hp
      obtain ⟨h, hh, hSh⟩ := hmatch _ _ hS
      refine ⟨h, fun γ => ?_, hSh⟩
      rw [hp1]
      exact (hpure ψ γ).trans (hh γ)
    | zero =>
      refine ⟨0, fun γ => ?_, map_zero S⟩
      rw [Prod.fst_zero, map_zero, factorSum_zero, factorSum_zero]
    | add p q _ _ hp hq =>
      obtain ⟨h₁, H₁, hS₁⟩ := hp
      obtain ⟨h₂, H₂, hS₂⟩ := hq
      refine ⟨h₁ + h₂, fun γ => ?_, by rw [map_add, hS₁, hS₂, Prod.snd_add]⟩
      rw [Prod.fst_add, map_add, factorSum_add, factorSum_add, H₁, H₂]
    | smul c p _ hp =>
      obtain ⟨h, H, hS⟩ := hp
      refine ⟨c • h, fun γ => ?_, by rw [map_smul, hS, Prod.smul_snd]⟩
      rw [Prod.smul_fst, map_smul, factorSum_smul, factorSum_smul, H]
  obtain ⟨h, hh, hSh⟩ := hall _ hfz
  refine ⟨h, fun γ => ?_, hSh⟩
  rw [← hh γ]
  exact congrArg (O.factorSum i γ) (P.symm_apply_apply f).symm

end Langlands.Endoscopy.Tempered
