import Langlands.Endoscopy.Weighted.OuterFiber

/-! # Outer descent for a moving orbital integral, given the two descent steps -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e u v d y w z

/-- Generic equality is eventual equality in the general position filter. -/
theorem genericEq_iff_eventually {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {f g : Torus F I → ℂ} :
    GenericEq S f g ↔ ∀ᶠ b in 𝓝[positions F S] 1, f b = g b := by
  rw [eventually_nhdsWithin_iff]
  rfl

/-- Every finite combination of parabolic terms is eventually integrable, and after
multiplication by the external scalar its integral is generically a finite combination
of corrected terms. -/
theorem span_parabolicTerms (hP : ParabolicFiberStatement.{t,m,e,d,y,w,z})
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {D : Type d} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    {A : Subgroup D} {ν : Measure (LeftQuotient A)} {δ : Torus F I → ℂ}
    {f : Torus F I → LeftQuotient A → ℂ}
    (hf : f ∈ Submodule.span ℂ (parabolicTerms.{t,m,e,d,y,w,z} S A ν δ)) :
    (∀ᶠ b in 𝓝[positions F S] 1, Integrable (f b) ν) ∧
      ∃ g ∈ Submodule.span ℂ (correctedTerms.{t,m,e} F I S),
        GenericEq S (fun b => δ b * ∫ q, f b q ∂ν) g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨Y, _, _, C, Q, hpar, hQ, rfl⟩ := hf
    obtain ⟨g, hg, hge⟩ := hP F I S Q ν hpar (hQ.mono fun b hb => hb.2)
    refine ⟨hQ.mono fun b hb => hb.2, g, hg, genericEq_iff_eventually.2 ?_⟩
    filter_upwards [hQ, genericEq_iff_eventually.1 hge] with b hb hgb
    rw [← hb.1]
    exact hgb
  | zero =>
    refine ⟨Eventually.of_forall fun b => integrable_zero _ _ _, 0, Submodule.zero_mem _,
      genericEq_iff_eventually.2 (Eventually.of_forall fun b => ?_)⟩
    simp
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨i₁, g₁, hg₁, e₁⟩ := h₁
    obtain ⟨i₂, g₂, hg₂, e₂⟩ := h₂
    refine ⟨?_, g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, genericEq_iff_eventually.2 ?_⟩
    · filter_upwards [i₁, i₂] with b h₁ h₂ using h₁.add h₂
    · filter_upwards [i₁, i₂, genericEq_iff_eventually.1 e₁, genericEq_iff_eventually.1 e₂]
        with b h₁ h₂ h₃ h₄
      simp only [Pi.add_apply]
      rw [integral_add h₁ h₂, mul_add, h₃, h₄]
  | smul c f _ h =>
    obtain ⟨i, g, hg, e⟩ := h
    refine ⟨?_, c • g, Submodule.smul_mem _ _ hg, genericEq_iff_eventually.2 ?_⟩
    · filter_upwards [i] with b h using h.smul c
    · filter_upwards [genericEq_iff_eventually.1 e] with b h
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, ← h]
      ring

/-- `ParabolicFiberStatement` and `OuterQuotientStatement` imply `OuterFiberStatement`. -/
theorem outerFiber_of_parabolicFiber_of_outerQuotient
    (hP : ParabolicFiberStatement.{t,m,e,d,y,w,z}) (hQ : OuterQuotientStatement.{u,d}) :
    OuterFiberStatement.{t,m,e,u,v,d,y,w,z} := by
  intro F _ _ _ _ I _ S G _ _ _ _ _ _ _ _ D _ _ _ _ _ _ _ _ X B H Z A dg _ dd _ P O j R L N hOuter
  obtain ⟨K, T, hK, hT, hev, hfib⟩ := hOuter
  obtain ⟨T₀, hT₀T, -, -, hT₀⟩ := hQ O K hK T hT
  have key : ∀ g ∈ T₀, ∃ φ : Torus F I → ℂ,
      φ ∈ Submodule.span ℂ (correctedTerms.{t,m,e} F I S) ∧
      ∀ᶠ b in 𝓝[positions F S] 1, Integrable (outerFiber j (P.integrand b) g) L.ν ∧
        P.δ b * ∫ q, outerFiber j (P.integrand b) g q ∂L.ν = φ b := by
    intro g hg
    obtain ⟨f, hf, hfe⟩ := hfib g (hT₀T g hg)
    obtain ⟨hint, φ, hφ, hφe⟩ := span_parabolicTerms hP hf
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [hfe, hint, genericEq_iff_eventually.1 hφe] with b h₁ h₂ h₃
    rw [h₁]
    exact ⟨h₂, h₃⟩
  choose! φ hφ hφe using key
  have hall : ∀ᶠ b in 𝓝[positions F S] 1, ∀ g ∈ T₀,
      Integrable (outerFiber j (P.integrand b) g) L.ν ∧
        P.δ b * ∫ q, outerFiber j (P.integrand b) g q ∂L.ν = φ g b :=
    (eventually_all_finset T₀).2 hφe
  have hmain : ∀ᶠ b in 𝓝[positions F S] 1, Integrable (P.integrand b) R.ν ∧
      P.integral R.ν b = ∑ g ∈ T₀, (O.ν.real (cosetImage H K.toSubgroup g) : ℂ) * φ g b := by
    filter_upwards [hev, hall] with b ⟨hm, hs, hk⟩ hb
    have h := hT₀ j R L N (P.integrand b) hm hs hk
    have hi : Integrable (P.integrand b) R.ν := h.1.2 fun g hg => (hb g hg).1
    refine ⟨hi, ?_⟩
    rw [MovingOrbit.integral, h.2 hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← (hb g hg).2]
    ring
  refine ⟨hmain.mono fun b hb => hb.1,
    ∑ g ∈ T₀, (O.ν.real (cosetImage H K.toSubgroup g) : ℂ) • φ g,
    Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (hφ g hg),
    genericEq_iff_eventually.2 ?_⟩
  filter_upwards [hmain] with b hb
  rw [hb.2, Finset.sum_apply]
  rfl

end Langlands.Endoscopy.Weighted.Unramified
