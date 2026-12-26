import Langlands.Endoscopy.GenericIntertwining.TestedEntry

/-! # Classical normalizing factors on the ambient group -/

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights

open Langlands.LocalFactor.CommonClosure Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable Component

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D P : Parabolic G}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup G}
    {w : Lift D P} {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {π : ℂ → Representation ℂ D.M V} {L : ∀ z, SameLeviFamily D.M (π z)}
    {σ : SignedPermutation m} {s : ℂ}

/-- The operator on the ambient induced space, using the original lift
for the classical factor and for the same-Levi entry. -/
def ambientOperator (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (L : ∀ z, SameLeviFamily D.M (π z)) :
    (D.ind (π 0)).IntertwiningMap (P.ind (w.act (π 0))) :=
  w.normalizedOperator (π 0) (SameLeviFamily.normalizedValue K
    (parabolicsWithLevi W.std D.M) π L W.normalizer 0) W.base

omit [LocallyCompactSpace G] in
theorem ambient_cancellation (W : x.WeylWeights w d l k ι η) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.factors.table.normalizer d l z *
      (W.correction z * (W.normalizer z D.toLevi w.pullback)⁻¹) = 1 := by
  have red := x.reduction d W.decomposes
  filter_upwards [red.scalar, red.scalar_ne, W.normalization] with z hz hn hs
  rw [hs, ← hz, mul_inv_cancel₀ hn]

variable [MeasurableSpace G]

/-- The ordinary ambient equation from the product of inversion
coefficients on an accumulating set. -/
theorem ordinary (W : x.WeylWeights w d l k ι η) (y : w.JacquetLine K π)
    (hw : w.rep ∈ K) (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (hL : D.toLevi.MeromorphicEntry w.pullback K π (fun z => L z D.toLevi w.pullback))
    (hs : s ∈ y.S)
    (hc : ∃ᶠ z in 𝓝[≠] s, ∀ f : D.sections (π z),
      (x.factors.table.coefficients d l z).prod *
        (y.Ωw z).val (w.normalizedOperator (π z) (L z) 1 f) = (y.Ω z).val f)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue K (parabolicsWithLevi W.std D.M)
      π L W.normalizer 0 R) :
    w.WhittakerEquation (π 0) (W.ambientOperator K π L) (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨h₁, h₂⟩ := framed_membership w W.source W.target
  have hm : MeromorphicOn (fun z => (x.factors.table.coefficients d l z).prod) y.S := by
    rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S
  unfold ambientOperator
  rw [← W.correction_zero]
  exact y.whittaker_of_meromorphic hw h₁ h₂ hL hs hm hc (x.factors.table.limit d h.stable hl he)
    (SameLeviFamily.isNormalizedValue_choice hex) W.analytic W.ambient_cancellation

variable [BorelSpace G] {H : Subgroup G} [LocallyCompactSpace H]
    {U : Type*} [AddCommGroup U] [Module ℂ U] {I : Type*} [Fintype I]
    {ε : Conjugator D P} {u₀ : Lift D D}
    {hN : P.N ≤ H} {hP : D.N ≤ H} {hu : (ε.residual u₀).rep ∈ H}
    {τ : I → ℂ → Representation ℂ (part hN).M U}
    [MeasurableSpace (WeylQuotient D.N u₀.pullback.N 1)]
    [BorelSpace (WeylQuotient D.N u₀.pullback.N 1)]
    [MeasurableSpace u₀.domain] [BorelSpace u₀.domain]
    [MeasurableSpace (ε.residual u₀).domain] [BorelSpace (ε.residual u₀).domain]
    [MeasurableSpace (partLift hN hP (ε.residual u₀) hu).domain]
    [BorelSpace (partLift hN hP (ε.residual u₀) hu).domain]

/-- The original classical frame determines both scalars. Only the
residual operator is passed to the subgroup. -/
theorem projected (W : x.WeylWeights u₀ d l k ι η)
    {b : (ε.residual u₀).JacquetLine K (fun z => ε.toLift.act (π z))}
    (Y : ProjectedLine b hN hP hu τ)
    (hε : ε.rep ∈ K) (hi : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (hk : u₀.rep ∈ K) (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (hL : D.toLevi.MeromorphicEntry u₀.pullback K π (fun z => L z D.toLevi u₀.pullback))
    (hs : s ∈ b.S)
    (hd : P.toLevi.HasFlatExtensions K (fun z => ε.toLift.act (π z)))
    (ht : D.toLevi.HasFlatExtensions K (fun z => (ε.residual u₀).act (ε.toLift.act (π z))))
    {ν : Measure (WeylQuotient D.N u₀.pullback.N 1)} {μ : Measure u₀.domain}
    {m₀ : Measure (ε.residual u₀).domain}
    {n : Measure (partLift hN hP (ε.residual u₀) hu).domain}
    (hq : MeasurePreserving u₀.transports_pullback.quotient ν μ)
    (hpull : MeasurePreserving (ε.quotient u₀) m₀ μ)
    (hm : MeasurePreserving (partQuotient hN hP (ε.residual u₀) hu) m₀ n)
    (hM : IsClosed (P.M : Set G))
    (hc : ∃ᶠ z in 𝓝[≠] s, z ∈ b.S ∧
      D.toLevi.Realizes u₀.pullback (π z) ν (L z D.toLevi u₀.pullback) ∧
      Y.OnSubgroup n z (x.factors.table.coefficients d l z).prod)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue K (parabolicsWithLevi W.std D.M)
      π L W.normalizer 0 R) :
    u₀.ExceptionalEquation ε (π 0) (W.ambientOperator K π L)
      (b.Ω 0) (ε.target u₀ (π 0) (b.Ωw 0)) := by
  obtain ⟨h₁, h₂⟩ := framed_membership u₀ W.source W.target
  have hmer : MeromorphicOn (fun z => (x.factors.table.coefficients d l z).prod) b.S := by
    rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic b.S
  unfold ambientOperator
  rw [← W.correction_zero]
  exact Y.exceptional_of_integrals hε hi hk h₁ h₂ hL hs hmer hd ht hq hpull hm hM hc
    (x.factors.table.limit d h.stable hl he) (SameLeviFamily.isNormalizedValue_choice hex)
    W.analytic W.ambient_cancellation

end Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
