import Langlands.Endoscopy.Tempered.PacketChartStatement

/-! # Restricting ordered orbital equations to connected tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis Generic TraceFormula
open QuotientIntegration BaseChange MulAction ChartRows
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalGroup.conjugation

universe u v w i g r o a h j k l t

namespace TablePlace

section Component

variable (L : LocalGroup.{g}) {H : Type h} [Group H] [TopologicalSpace H]
    (c : H ≃ₜ* connected L)

private abbrev liftTest (f : SchwartzBruhat H) : SchwartzBruhat L.X :=
  SchwartzBruhat.extendZero (U := (connected L : Set L.X)) L.identity.isOpen
    (Hecke.TestFunction.pullback c.symm.toHomeomorph f)

private theorem liftTest_apply (f : SchwartzBruhat H) (z : H) :
    liftTest L c f (c z).val = f z := by
  unfold liftTest
  rw [SchwartzBruhat.extendZero_apply_of_mem _ _ (c z).property]
  change f (c.symm (c z)) = f z
  rw [c.symm_apply_apply]

private theorem liftTest_support (f : SchwartzBruhat H) :
    Function.support (liftTest L c f) ⊆ (connected L : Set L.X) := by
  intro x hx
  by_contra hn
  exact hx (SchwartzBruhat.extendZero_apply_of_not_mem _ _ hn)

private theorem outside (X : OrbitTerm (LocalGroup.Cut.measure L L.identity) L.X)
    (hx : X.x ∉ connected L) (f : SchwartzBruhat H) : X.integral (liftTest L c f) = 0 := by
  let := X.space
  have hz : ActionOrbital.orbitFunction (connected L) X.x (liftTest L c f) = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h z =>
      change liftTest L c f (z.val⁻¹ * X.x * (z.val⁻¹)⁻¹) = 0
      rw [inv_inv]
      by_contra hn
      have hm := liftTest_support L c f (show z.val⁻¹ * X.x * z.val ∈
        Function.support (liftTest L c f) from hn)
      have hh := (connected L).mul_mem ((connected L).mul_mem z.property hm)
        ((connected L).inv_mem z.property)
      exact hx (by simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hh)
  change (∫ q, ActionOrbital.orbitFunction (connected L) X.x (liftTest L c f) q ∂X.ν) = 0
  rw [hz]
  simp

variable [IsTopologicalGroup H]

private theorem moved_integral {y : H}
    {ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) y))}
    {X : OrbitTerm (LocalGroup.Cut.measure L L.identity) L.X}
    (h : Moved L c y ν X) (f : SchwartzBruhat H) :
    Integrable (twistedOrbitFunction (MonoidHom.id H) y f) ν ∧
      X.integral (liftTest L c f) = orbitalIntegral y ν f := by
  let := X.space
  let := X.borel
  obtain ⟨w, hx, e, hm, he⟩ := h
  let φ := ActionOrbital.orbitFunction (connected L) X.x (liftTest L c f)
  have hf : φ ∘ e.toMeasurableEquiv = twistedOrbitFunction (MonoidHom.id H) y f := by
    funext q
    induction q using Quotient.inductionOn with
    | h z =>
      change φ (e (Quotient.mk _ z)) = f (z⁻¹ * y * z)
      rw [he]
      change liftTest L c f ((w⁻¹ * c z : connected L).val⁻¹ * X.x *
        ((w⁻¹ * c z : connected L).val⁻¹)⁻¹) = _
      rw [hx, ← liftTest_apply L c f (z⁻¹ * y * z), map_mul, map_mul, map_inv]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
  have hi : Integrable φ X.ν := X.integrable (liftTest L c f)
  change Measure.map e.toMeasurableEquiv ν = X.ν at hm
  rw [← hm] at hi
  refine ⟨hf ▸ (integrable_map_equiv e.toMeasurableEquiv φ).mp hi, ?_⟩
  change (∫ q, φ q ∂X.ν) = ∫ q, twistedOrbitFunction (MonoidHom.id H) y f q ∂ν
  rw [← hm, integral_map_equiv, ← hf]
  rfl

variable [MeasurableSpace H] [BorelSpace H] {I : Type i}
    {O : I → L.ConjugacyRow} {T : TwistedTransferDatum.{h,i,j} H (MonoidHom.id H) I}

private theorem restrict_rows (hr : ComponentRows L c O T) :
    Converges T ∧ ∀ γ f, L.orbital (O γ) (liftTest L c f) = ordinarySum T γ f := by
  constructor
  · intro γ b f
    obtain ⟨σ, _, hσ⟩ := hr γ
    exact (moved_integral L c (hσ b).2 f).1
  · intro γ f
    obtain ⟨σ, hs, hσ⟩ := hr γ
    simp only [LocalGroup.orbital, OrbitRow.value, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, ordinarySum]
    symm
    refine Fintype.sum_of_injective σ σ.injective _ _ ?_ ?_
    · intro b hb
      rw [outside L c _ (mt (hs b).mp hb) f, mul_zero]
    · intro b
      rw [(hσ b).1, (moved_integral L c (hσ b).2 f).2]

private theorem as_distribution (ht : Converges T) (γ : I) (f : SchwartzBruhat H) :
    distribution T ht γ f = ordinarySum T γ f := by
  simp only [distribution, ordinarySum, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, orbitalIntegralLinear_apply]

end Component

private theorem lift_tensor (L R : LocalGroup.{g})
    {H K : Type h} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
    (c : H ≃ₜ* connected L) (d : K ≃ₜ* connected R)
    (x : SchwartzBruhat H) (y : SchwartzBruhat K) :
    pairExtension L R (factorChart L R c d) (SchwartzBruhat.tensor x y) =
      SchwartzBruhat.tensor (liftTest L c x) (liftTest R d y) := by
  ext q
  unfold pairExtension
  rw [LinearMap.comp_apply]
  change _ = liftTest L c x q.1 * liftTest R d y q.2
  unfold liftTest
  by_cases h : q ∈ connectedPair L R
  · erw [SchwartzBruhat.extendZero_apply_of_mem
      (U := (connectedPair L R : Set (L.X × R.X))) _ _ h]
    rw [SchwartzBruhat.extendZero_apply_of_mem _ _ h.1,
      SchwartzBruhat.extendZero_apply_of_mem _ _ h.2]
    rfl
  · erw [SchwartzBruhat.extendZero_apply_of_not_mem
      (U := (connectedPair L R : Set (L.X × R.X))) _ _ h]
    by_cases hx : q.1 ∈ connected L
    · have hy : q.2 ∉ connected R := fun h' => h ⟨hx, h'⟩
      rw [SchwartzBruhat.extendZero_apply_of_not_mem _ _ hy, mul_zero]
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem _ _ hx, zero_mul]

end TablePlace
open TablePlace

/-- Allow independent group coordinates on the source as well as on the
two factors of the target. -/
theorem packetChartInCoordinates (P : TablePlace.{u,v,w,i,g,r,o,a})
    (O : LocalGroup.OrderedOrbits (P.B.group P.x) P.positiveGroup P.negativeGroup)
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H K : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (b : G ≃ₜ* P.H) (c : H ≃ₜ* connected P.positiveGroup) (d : K ≃ₜ* connected P.negativeGroup)
    (T : TwistedTransferDatum.{t,g,j} G (MonoidHom.id G) O.Regular)
    (A : TwistedTransferDatum.{h,g,k} H (MonoidHom.id H) O.Regular)
    (B : TwistedTransferDatum.{h,g,l} K (MonoidHom.id K) O.Regular)
    (full : ∀ f : SchwartzBruhat (P.B.group P.x).X, Function.support f ⊆ (P.H : Set (P.B.group P.x).X) →
      ∀ s : SchwartzBruhat (P.positiveGroup.X × P.negativeGroup.X),
        Function.support s ⊆ (P.orderedPair : Set (P.positiveGroup.X × P.negativeGroup.X)) →
        (P.pair.transfer.matching _ _ _ P.pair.xi f s ↔ O.Matches f s))
    (hT : ComponentRows (P.B.group P.x) b O.source T)
    (hA : ComponentRows P.positiveGroup c O.pos A) (hB : ComponentRows P.negativeGroup d O.neg B) :
    Converges T ∧ ∃ (hA : Converges A) (hB : Converges B), ∀ f s,
      P.chartMatches (factorChart P.positiveGroup P.negativeGroup c d)
        (Hecke.TestFunction.pullback b.symm.toHomeomorph f) s ↔
        ∀ γ, ordinarySum T γ f =
          Distribution.tensor (distribution A hA γ) (distribution B hB γ) s := by
  obtain ⟨ht, rt⟩ := restrict_rows _ _ hT
  obtain ⟨ha, ra⟩ := restrict_rows _ _ hA
  obtain ⟨hb, rb⟩ := restrict_rows _ _ hB
  refine ⟨ht, ha, hb, fun f s => ?_⟩
  let δ := factorChart P.positiveGroup P.negativeGroup c d
  have hf : P.extend (Hecke.TestFunction.pullback b.symm.toHomeomorph f) =
      liftTest (P.B.group P.x) b f := by
    ext z
    change SchwartzBruhat.extendZero (P.B.group P.x).identity.isOpen
      (Hecke.TestFunction.pullback b.symm.toHomeomorph f)
      ((1 : (P.B.group P.x).X)⁻¹ * z) = _
    rw [inv_one, one_mul]
  have hs : Function.support (pairExtension P.positiveGroup P.negativeGroup δ s) ⊆
      (P.orderedPair : Set (P.positiveGroup.X × P.negativeGroup.X)) := by
    intro z hz
    by_contra hn
    apply hz
    unfold pairExtension
    rw [LinearMap.comp_apply]
    exact SchwartzBruhat.extendZero_apply_of_not_mem _ _ hn
  unfold chartMatches
  rw [hf, full _ (liftTest_support _ _ _) _ hs]
  apply forall_congr'
  intro γ
  rw [rt γ, LocalGroup.OrderedOrbits.target]
  obtain ⟨n, x, y, hn⟩ := SchwartzBruhat.exists_tensor_expansion s
  have hex : s = ∑ b, SchwartzBruhat.tensor (x b) (y b) := by
    ext z
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact hn z.1 z.2
  rw [hex]
  simp only [δ, map_sum, lift_tensor, Distribution.tensor_apply_tensor, ra, rb, as_distribution]

/-- Change coordinates class by class, then extend the comparison from
pure tensors to every connected product test. -/
theorem packetChart : PacketChartStatement.{u,v,w,i,g,r,o,a,h,j,k,l} := by
  intro P O H K _ _ _ _ _ _ _ _ _ _ _ _ c d T A B full hT hA hB
  exact packetChartInCoordinates P O (.refl _) c d T A B full hT hA hB

end Langlands.Endoscopy.Tempered
