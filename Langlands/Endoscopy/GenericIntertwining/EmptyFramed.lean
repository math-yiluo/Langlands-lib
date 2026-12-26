import Langlands.Endoscopy.GenericIntertwining.EntrySpecialization

/-! # Specialization when no maximal move is required -/

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining

open QuotientIntegration WeylProductCoordinates
open Langlands.LocalFactor.CommonClosure
open ClassicalTable PairAssembly Aubert.General SignedPermutation

universe u uV v g₀ l₀ t₀ w₀

variable {H : Type g₀} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {D P : Parabolic H}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {K : Subgroup H}

namespace Conjugator

/-- On the one-point same-Levi quotient, probability normalization forces
the pullback of left translation. -/
theorem entry_left (e : Conjugator D P) (π : Representation ℂ D.M V)
    (hM : IsClosed (D.M : Set H)) (hπ : IsSmooth π)
    [MeasurableSpace (WeylQuotient D.N e.toLift.pullback.N 1)]
    {ν : Measure (WeylQuotient D.N e.toLift.pullback.N 1)} [IsProbabilityMeasure ν]
    {B : (D.ind π).IntertwiningMap (e.toLift.pullback.toParabolic.ind π)}
    (hB : D.toLevi.Realizes e.toLift.pullback π ν B) :
    B = e.toLift.toLeviIntegral (e.left π).toIntertwiningMap := by
  let := e.subsingleton_domain
  have : Subsingleton (WeylQuotient D.N e.toLift.pullback.N 1) :=
    ⟨fun a b => e.toLift.transports_pullback.quotient.injective (Subsingleton.elim _ _)⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change e.toLift.pullback.toParabolic.eval π (B f) g =
    e.toLift.pullback.toParabolic.eval π (e.toLift.toLeviIntegral (e.left π).toIntertwiningMap f) g
  rw [Lift.toLeviIntegral_eval, Representation.Equiv.coe_toIntertwiningMap, left_eval,
    inv_mul_cancel_left]
  obtain ⟨G, hG, ht⟩ := hB f g
  refine ht.unique (Plancherel.StandardIntertwining.compactCofinal hM) hπ ?_
  have he : G = fun _ => D.eval π f g := by
    funext t
    rw [Subsingleton.elim t (Quotient.mk _ (1 : e.toLift.pullback.N)), hG]
    simp
  rw [he]
  intro ℓ
  exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩

/-- The residual of two changes of parabolic is again a change of parabolic. -/
def residualChange (ε : Conjugator D P) (u₀ : Conjugator D D) : Conjugator P D where
  toLift := ε.residual u₀.toLift
  parabolic g := by
    have h := ε.parabolic (ε.rep⁻¹ * g * ε.rep)
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at h
    refine h.symm.trans ((u₀.parabolic _).trans ?_)
    simp only [residual, mul_inv_rev, inv_inv, mul_assoc]
  radical g := by
    have h := ε.radical (ε.rep⁻¹ * g * ε.rep)
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at h
    refine h.symm.trans ((u₀.radical _).trans ?_)
    simp only [residual, mul_inv_rev, inv_inv, mul_assoc]

theorem translate_left (ε : Conjugator D P) (u₀ : Conjugator D D)
    (π : Representation ℂ D.M V) :
    ε.translate u₀.toLift π ((ε.residualChange u₀).left (ε.toLift.act π)).toIntertwiningMap =
      (u₀.left π).toIntertwiningMap := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  refine (ε.translate_eval u₀.toLift π _ f g).trans ?_
  change D.eval ((ε.residualChange u₀).toLift.act (ε.toLift.act π))
    ((ε.residualChange u₀).left (ε.toLift.act π) (ε.left π f)) g =
    D.eval (u₀.toLift.act π) (u₀.left π f) g
  rw [left_eval, left_eval, left_eval]
  simp only [residualChange, residual, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

variable [MeasurableSpace H]

/-- The two actual Jacquet integrals coincide after translation on any
common open part of their convergence regions. -/
theorem left_coefficient (e : Conjugator D P) {π : ℂ → Representation ℂ D.M V}
    (y : e.toLift.JacquetLine K π)
    (hc : y.left = y.right.pullback e.rep) (hω : y.ω = y.ωw)
    {s : ℂ} (hs : s ∈ y.B ∩ y.B') :
    ∃ᶠ z in 𝓝[≠] s, ∀ f : D.sections (π z),
      1 * (y.Ωw z).val (e.left (π z) f) = (y.Ω z).val f := by
  apply Eventually.frequently
  have h := (y.source.openRegion.inter y.target.openRegion).eventually_mem hs
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with z hz
  intro f
  have h₁ := (y.source.integral z hz.1 f).2
  have h₂ := (y.target.integral z hz.2 (e.left (π z) f)).2
  rw [hc, hω] at h₁
  rw [JacquetCell.integrand_left] at h₂
  rw [one_mul]
  exact h₂.symm.trans h₁

end Conjugator

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m : ℕ} {x : PairAssembly.{u,uV} F E m} {d : Direction m}
    {K₀ : Type l₀} [Field K₀] {ι : Type t₀} [Fintype ι] {η : Type w₀}

omit [LocallyCompactSpace H] in
theorem PairAssembly.WeylWeights.empty_scalar {w : Lift D P}
    (W : x.WeylWeights w d [] K₀ ι η) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), 1 * (W.correction z * (W.normalizer z D.toLevi w.pullback)⁻¹) = 1 := by
  filter_upwards [W.normalization, W.decomposes.scalar x.lam] with z hz he
  rw [hz, he]
  simp

variable [MeasurableSpace H] {π : ℂ → Representation ℂ D.M V}
    {L : ∀ z, SameLeviFamily D.M (π z)}

namespace Conjugator

/-- The ordinary empty-word comparison uses the probability integral of
the single entry and the translated Jacquet cell. -/
theorem framed_empty (e : Conjugator D P)
    (W : x.WeylWeights e.toLift d [] K₀ ι η)
    (hK : e.rep ∈ K) (hM : IsClosed (D.M : Set H)) (hπ : ∀ z, IsSmooth (π z))
    [MeasurableSpace (WeylQuotient D.N e.toLift.pullback.N 1)]
    {ν : Measure (WeylQuotient D.N e.toLift.pullback.N 1)} [IsProbabilityMeasure ν]
    (hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D.toLevi.Realizes e.toLift.pullback (π z) ν
      (L z D.toLevi e.toLift.pullback))
    (y : e.toLift.JacquetLine K π) (hc : y.left = y.right.pullback e.rep)
    (hω : y.ω = y.ωw) (ho : (y.B ∩ y.B').Nonempty)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue K (parabolicsWithLevi W.std D.M)
      π L W.normalizer 0 R) :
    let R := SameLeviFamily.normalizedValue K (parabolicsWithLevi W.std D.M) π L W.normalizer 0
    e.toLift.WhittakerEquation (π 0) (e.toLift.normalizedOperator (π 0) R W.base)
      (y.Ω 0) (y.Ωw 0) := by
  rw [← W.correction_zero]
  obtain ⟨s, hs⟩ := ho
  obtain ⟨h₁, h₂⟩ := framed_membership e.toLift W.source W.target
  refine y.whittaker_of_entry (J := fun z => (e.left (π z)).toIntertwiningMap)
    (c := fun _ => 1) (a := fun _ => 1) hK h₁ h₂ ?_ (y.source.region hs.1)
    (fun _ _ => analyticAt_const.meromorphicAt) (e.left_coefficient y hc hω hs) ?_ ?_
    (SameLeviFamily.isNormalizedValue_choice hex) W.analytic W.empty_scalar
  · exact hL.mono fun z hz => e.entry_left (π z) hM (hπ z) hz
  · intro f hf
    exact (y.target.analytic _ (e.flat hK hf)).meromorphicOn
  · simpa only [Pi.mul_def, one_mul] using
      (tendsto_const_nhds (x := (1 : ℂ)) (f := 𝓝[≠] (0 : ℂ)))

/-- With no residual inversion, the left translation on the source is
still present in the exceptional equation. -/
theorem framed_empty_exceptional (ε : Conjugator D P) (u₀ : Conjugator D D)
    (W : x.WeylWeights u₀.toLift d [] K₀ ι η)
    (hK : u₀.rep ∈ K) (hε : ε.rep ∈ K)
    (hi : ∀ g : H, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (hM : IsClosed (D.M : Set H)) (hπ : ∀ z, IsSmooth (π z))
    [MeasurableSpace (WeylQuotient D.N u₀.toLift.pullback.N 1)]
    {ν : Measure (WeylQuotient D.N u₀.toLift.pullback.N 1)} [IsProbabilityMeasure ν]
    (hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D.toLevi.Realizes u₀.toLift.pullback (π z) ν
      (L z D.toLevi u₀.toLift.pullback))
    (y : (ε.residual u₀.toLift).JacquetLine K (fun z => ε.toLift.act (π z)))
    (hc : y.left = y.right.pullback (ε.residual u₀.toLift).rep)
    (hω : y.ω = y.ωw) (ho : (y.B ∩ y.B').Nonempty)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue K (parabolicsWithLevi W.std D.M)
      π L W.normalizer 0 R) :
    let R := SameLeviFamily.normalizedValue K (parabolicsWithLevi W.std D.M) π L W.normalizer 0
    u₀.toLift.ExceptionalEquation ε (π 0) (u₀.toLift.normalizedOperator (π 0) R W.base)
      (y.Ω 0) (ε.target u₀.toLift (π 0) (y.Ωw 0)) := by
  rw [← W.correction_zero]
  obtain ⟨s, hs⟩ := ho
  obtain ⟨h₁, h₂⟩ := framed_membership u₀.toLift W.source W.target
  have hr : (ε.residual u₀.toLift).rep ∈ K := K.mul_mem hK (K.inv_mem hε)
  refine ε.exceptional_of_entry u₀.toLift hε hi
    (J := fun z => ((ε.residualChange u₀).left (ε.toLift.act (π z))).toIntertwiningMap)
    (c := fun _ => 1) (a := fun _ => 1) y hr h₁ h₂ ?_ (y.source.region hs.1)
    (fun _ _ => analyticAt_const.meromorphicAt) ((ε.residualChange u₀).left_coefficient y hc hω hs) ?_ ?_
    (SameLeviFamily.isNormalizedValue_choice hex) W.analytic W.empty_scalar
  · filter_upwards [hL] with z hz
    rw [ε.translate_left]
    exact u₀.entry_left (π z) hM (hπ z) hz
  · intro f hf
    exact (y.target.analytic _ ((ε.residualChange u₀).flat hr hf)).meromorphicOn
  · simpa only [Pi.mul_def, one_mul] using
      (tendsto_const_nhds (x := (1 : ℂ)) (f := 𝓝[≠] (0 : ℂ)))

end Conjugator

end Langlands.Endoscopy.GenericIntertwining
