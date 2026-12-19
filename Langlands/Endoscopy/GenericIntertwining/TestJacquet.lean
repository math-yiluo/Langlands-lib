import Langlands.Endoscopy.GenericIntertwining.FlatTest

/-! # Jacquet continuation on a compact open outer test -/

noncomputable section

open MeasureTheory Topology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.GenericIntertwining.Refinement

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G]
  {Q L U : Subgroup G} {D : OuterParabolic Q L U} {S : Refinement D}

section Integral

variable {Y : Subgroup G} [MeasurableSpace Y] {A : SmoothRep.{0,u,v} ℂ S.M}
  {w : G} {χ : Y →* ℂˣ} {μ : Measure Y} {Ω : S.inside A →ₗ[ℂ] ℂ} {Λ : S.direct A →ₗ[ℂ] ℂ}

/-- On a test where the outer character is trivial, the outer integral
reduces to a volume times the inner value. -/
theorem IsOuterJacquet.test (h : IsOuterJacquet (S := S) (A := A) w χ μ Ω Λ)
    {W : Set Y} (hW : MeasurableSet W) (hχ : ∀ y ∈ W, χ y = 1)
    {φ : S.inside A} {f : S.direct A} (hf : IsOuterTest (S := S) (A := A) w⁻¹ W φ f) :
    Λ f = (μ.real W : ℂ) * Ω φ := by
  have he : (fun y : Y => Ω (S.slice A (w⁻¹ * y) f) * (χ y : ℂ)⁻¹) =
      W.indicator (fun _ => Ω φ) := by
    funext y
    by_cases hy : y ∈ W
    · rw [hf.1 y hy, hχ y hy, Units.val_one, inv_one, mul_one, Set.indicator_of_mem hy]
    · rw [hf.2 y hy, map_zero, zero_mul, Set.indicator_of_notMem hy]
  rw [← (h f).2, he, integral_indicator_const _ hW, Complex.real_smul]

end Integral

variable [MeasurableSpace G] {V : Subgroup G} {Vi : Subgroup L}
  {E : Type v} [AddCommGroup E] [Module ℂ E]

/-- Values on small compact open outer tests. The neighborhood can depend
on the functional and its inducing data. -/
def IsTestJacquet (S : Refinement D) (A : SmoothRep.{0,u,v} ℂ S.M) (o : JacquetCell V)
    (Ω : S.inside A →ₗ[ℂ] ℂ) (Λ : S.direct A →ₗ[ℂ] ℂ) : Prop :=
  ∃ O ∈ 𝓝 (1 : o.domain), ∀ W : OpenSubgroup o.domain, IsCompact (W : Set o.domain) →
    (W : Set o.domain) ⊆ O → ∀ (φ : S.inside A) (f : S.direct A),
      IsOuterTest (S := S) (A := A) o.long⁻¹ (W : Set o.domain) φ f →
      Λ f = (o.μ.real (W : Set o.domain) : ℂ) * Ω φ

variable {K : Subgroup G} {H : Subgroup L} {π : ℂ → Representation ℂ S.M E}
  {hs : ∀ t, IsSmooth (π t)} {R A : Set ℂ}
  {Ω : ∀ t, S.inside (SmoothRep.of (π t) (hs t)) →ₗ[ℂ] ℂ}
  {c o : JacquetCell V} {i : JacquetCell Vi} {χ : V →* ℂˣ} {ψ : Vi →* ℂˣ}
  {ω : Module.Dual ℂ E}
  {Λ : ∀ t, Whittaker.functionals V χ (S.ambientParabolic.ind (π t))}

local notation "B" t => SmoothRep.of (π t) (hs t)

/-- Continue the test formula from the initial region of a single Jacquet
family. Only the inner value on a flat slice needs to vary analytically. -/
theorem isTestJacquet_of_continues [LocallyCompactSpace L] [BorelSpace G]
    [LocallyCompactSpace c.domain] [SFinite i.μ] [SFinite o.μ]
    (p : JacquetCoordinates c o i) (hχ : p.Matches χ ψ) (hvol : p.Calibrated)
    (z : S.P) (hw : c.long = o.long * (i.long : G) * z)
    (hl : D.half i.long = 1) (hi : Jacquet.Localization.IsLimitOfCompactSubgroups i.domain)
    (hΛ : c.Continues χ S.ambientParabolic K π ω Λ R A)
    (m : S.InnerModel K H) (hx : o.long⁻¹ ∈ K)
    (ho : ∀ᶠ y : o.domain in 𝓝 1, χ (Subgroup.inclusion o.le y) = 1)
    (hΩ : ∀ t ∈ A, ∀ φ : S.inside (B t),
      i.HasIntegral ψ S.innerParabolic (S.innerRep (B t)) (S.shiftFunctional (B t) z ω)
        φ (Ω t φ))
    (ha : ∀ φ : ∀ t, S.inside (B t), Flat S.innerParabolic H (fun t => S.innerRep (B t)) φ →
      AnalyticOnNhd ℂ (fun t => Ω t (φ t)) R) :
    S.IsTestJacquet (B 0) o (Ω 0) (Λ 0).val := by
  have hk : ∀ᶠ y : o.domain in 𝓝 1, (y : G) ∈ K :=
    (hΛ.isOpen.preimage continuous_subtype_val).mem_nhds K.one_mem
  refine ⟨_, Filter.inter_mem hk ho, ?_⟩
  intro W _ hW φ f₀ htest
  obtain ⟨f, hf, he⟩ := hΛ.lifts f₀
  subst f₀
  let g (t : ℂ) := S.slice (B t) o.long⁻¹ (f t)
  have hg : g 0 = φ := by simpa [g] using htest.1 1 W.one_mem
  let r : ℂ := o.μ.real (W : Set o.domain)
  have hb : AnalyticOnNhd ℂ (fun t => r * Ω t (g t)) R :=
    analyticOnNhd_const.mul (ha g (flat_slice hs hf m.le hx))
  have hev := hΛ.eval_zero hf hb (by
    intro t ht
    have hstep := S.isOuterJacquet_of_jacquet (B t) p hχ z hw hl hi hvol ω
      (Ω t) (Λ t).val (hΩ t ht) (hΛ.integral t ht)
    have htst := flat_outerTest hs hf hΛ.iwasawa m hx W.one_mem
      (fun y hy => (hW hy).1) htest t
    exact ⟨(hΛ.integral t ht (f t)).1, (hΛ.integral t ht (f t)).2.trans
      (hstep.test W.isOpen.measurableSet (fun y hy => (hW hy).2) htst)⟩)
  exact hev.trans (congrArg (fun a => r * Ω 0 a) hg)

/-- With a fixed shifted Levi functional on the initial region, two
ordinary continuation statements supply the analytic hypotheses. -/
theorem isTestJacquet_of_stages [LocallyCompactSpace L] [BorelSpace G]
    [LocallyCompactSpace c.domain] [SFinite i.μ] [SFinite o.μ]
    (p : JacquetCoordinates c o i) (hχ : p.Matches χ ψ) (hvol : p.Calibrated)
    (z : S.P) (hw : c.long = o.long * (i.long : G) * z)
    (hl : D.half i.long = 1) (hi : Jacquet.Localization.IsLimitOfCompactSubgroups i.domain)
    (hΛ : c.Continues χ S.ambientParabolic K π ω Λ R A)
    (hle : ∀ l ∈ H, (l : G) ∈ K) (hx : o.long⁻¹ ∈ K)
    (ho : ∀ᶠ y : o.domain in 𝓝 1, χ (Subgroup.inclusion o.le y) = 1)
    {η : Module.Dual ℂ E} (hz : ∀ t ∈ A, S.shiftFunctional (B t) z ω = η)
    {Ωi : ∀ t, Whittaker.functionals Vi ψ (S.innerParabolic.ind (S.innerRep (B t)))}
    {R' A' : Set ℂ}
    (hΩ : i.Continues ψ S.innerParabolic H (fun t => S.innerRep (B t)) η Ωi R' A')
    (hR : R ⊆ R') (hA : A ⊆ A') :
    S.IsTestJacquet (B 0) o (Ωi 0).val (Λ 0).val := by
  refine isTestJacquet_of_continues (Ω := fun t => (Ωi t).val) (hs := hs) p hχ hvol z hw
    hl hi hΛ ⟨hle, hΩ.iwasawa⟩ hx ho ?_ ?_
  · intro t ht φ
    rw [hz t ht]
    exact hΩ.integral t (hA ht) φ
  · intro φ hf
    exact (hΩ.analytic φ hf).mono hR

end Langlands.Endoscopy.GenericIntertwining.Refinement
