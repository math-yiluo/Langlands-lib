import Langlands.Analysis.Local.QuotientCompactOpenDescent
import Langlands.TraceFormula.AbstractSimpleWeightedStatement

/-!
# Weighted orbital integrals descended to a subgroup through a compact open subgroup

Let `j : H →* G` be a closed embedding of locally compact, second countable groups with left Haar
measures `μG`, `μH`, and `K` a compact open subgroup of `G`. For a measurable function `Φ` on `G`
that is left invariant under `S = j(T)` and right invariant under `K`, and supported in `j(H) K`,

`∫_{S\G} Φ = μG(K) μH(K ∩ H)⁻¹ ∫_{T\H} Φ ∘ j`

(`IsCompatible.integral_descend_eq_of_rightInvariant`). Applied to the weighted orbit integrand
`g ↦ ω(g) f(g⁻¹ j(γ) g)` of a function `f` invariant under conjugation by `K`, with `ω` trivial
on `K`, and when the centralizer of `j(γ)` in `G` lies in `j(H)`, this compares the weighted
orbital integral of `f` at `j(γ)` on `G` with that of `f ∘ j` at `γ` on `H`
(`weightedOrbitalIntegral_eq_of_compactOpen`). This is the measure-theoretic step of
Waldspurger 1991, VI 4. See the paired Markdown.
-/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Set Topology
open Langlands.TraceFormula

universe uG uH

section CompactOpen

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
variable {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [T2Space H] [LocallyCompactSpace H]

/-- **Integrals over `S \ G` of right `K`-invariant functions through a subgroup.** In the setting
of `IsCompatible.integral_descend_eq_of_compactOpen`, if `Φ` is moreover invariant under right
translation by `K`, then `∫_{S\G} Φ dνS = μG(K) μH(K ∩ H)⁻¹ ∫_{T\H} Φ ∘ j dνT`. -/
theorem IsCompatible.integral_descend_eq_of_rightInvariant (j : H →* G)
    (hj : IsClosedEmbedding j)
    {μG : Measure G} [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    {μH : Measure H} [μH.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μH]
    [μH.IsOpenPosMeasure]
    (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {S : Subgroup G} {T : Subgroup H} (hT : IsClosed (T : Set H)) (hS : S = T.map j)
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
    {μS : Measure S} [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS]
    [μS.IsOpenPosMeasure]
    {μT : Measure T} [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
    [μT.IsOpenPosMeasure]
    (hmap : μS.map Subtype.val = μT.map fun t : T => j t)
    [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    {νS : Measure (LeftQuotient S)} (hνS : IsCompatible S μG μS νS)
    {νT : Measure (LeftQuotient T)} (hνT : IsCompatible T μH μT νT)
    (Φ : G → ℂ) (hΦm : Measurable Φ) (hΦS : ∀ s : S, ∀ g, Φ (s.val * g) = Φ g)
    (hΦK : ∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g)
    (hsupp : ∀ g, Φ g ≠ 0 → ∃ h : H, ∃ κ ∈ K, g = j h * κ)
    (hint : Integrable (descend S Φ hΦS) νS)
    (hΦT : ∀ t : T, ∀ h, Φ (j (t.val * h)) = Φ (j h)) :
    ∫ q, descend S Φ hΦS q ∂νS =
      ((μG K).toReal / (μH (K.comap j)).toReal : ℝ) •
        ∫ q, descend T (fun h => Φ (j h)) hΦT q ∂νT := by
  have hΨT : ∀ t : T, ∀ h,
      (μG.real K • Φ (j (t.val * h)) : ℂ) = μG.real K • Φ (j h) := by
    intro t h
    rw [hΦT t h]
  rw [hνS.integral_descend_eq_of_compactOpen j hj K hKo hKc hT hS hmap hνT Φ hΦm hΦS hsupp hint
    (fun h => μG.real K • Φ (j h)) (fun h => ?_) hΨT]
  · have hdesc : descend T (fun h => μG.real K • Φ (j h)) hΨT =
        fun q => μG.real K • descend T (fun h => Φ (j h)) hΦT q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    rw [hdesc, integral_smul, smul_smul, measureReal_def, div_eq_inv_mul]
  · rw [setIntegral_congr_fun hKo.measurableSet (g := fun _ => Φ (j h))
      (fun κ hκ => hΦK (j h) κ hκ), setIntegral_const]

end CompactOpen

section Centralizer

/-- The centralizer of an element of a Hausdorff topological group is closed. -/
theorem isClosed_twistedCentralizer_id {H : Type uH} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] (δ : H) :
    IsClosed (twistedCentralizer (MonoidHom.id H) δ : Set H) := by
  have hc : Continuous fun x : H => x⁻¹ * δ * (MonoidHom.id H) x :=
    (continuous_inv.mul continuous_const).mul continuous_id
  exact isClosed_eq hc continuous_const

/-- Under an injective homomorphism `j`, the centralizer of `j γ` in `G` is the image of the
centralizer of `γ` in `H` as soon as it lies in `j(H)`. -/
theorem twistedCentralizer_eq_map {G : Type uG} [Group G] {H : Type uH} [Group H] {j : H →* G}
    (hj : Function.Injective j) (γ : H)
    (hjS : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (j γ), ∃ h : H, j h = c) :
    twistedCentralizer (MonoidHom.id G) (j γ) =
      (twistedCentralizer (MonoidHom.id H) γ).map j := by
  ext c
  constructor
  · intro hc
    obtain ⟨h, rfl⟩ := hjS c hc
    refine ⟨h, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_twistedCentralizer]
    rw [mem_twistedCentralizer] at hc
    apply hj
    simpa only [map_mul, map_inv, MonoidHom.id_apply] using hc
  · rintro ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, mem_twistedCentralizer] at hh
    rw [mem_twistedCentralizer]
    simp only [MonoidHom.id_apply] at hh ⊢
    rw [← map_inv, ← map_mul, ← map_mul, hh]

end Centralizer

section Orbital

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
variable {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [T2Space H] [LocallyCompactSpace H]

/-- **Weighted orbital integrals descended to a subgroup.** Let `j : H →* G` be a closed
embedding, `K` a compact open subgroup of `G`, `γ ∈ H` such that the centralizer of `j γ` in `G`
lies in `j(H)`, `ω` a continuous character of `G` trivial on that centralizer and on `K`, and `f`
a measurable function invariant under conjugation by `K` such that `f(g⁻¹ j(γ) g) ≠ 0` only for
`g ∈ j(H) K`. For corresponding right Haar measures on the centralizers and compatible quotient
measures, if the orbit integrand on `G` is integrable,
`∫_{G_{jγ}\G} ω(g) f(g⁻¹ jγ g) = μG(K) μH(K ∩ H)⁻¹ ∫_{H_γ\H} ω(j h) f(j(h⁻¹ γ h))`. -/
theorem weightedOrbitalIntegral_eq_of_compactOpen (j : H →* G) (hj : IsClosedEmbedding j)
    {μG : Measure G} [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    {μH : Measure H} [μH.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μH]
    [μH.IsOpenPosMeasure]
    (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (γ : H)
    (hjS : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (j γ), ∃ h : H, j h = c)
    [MeasurableSpace (twistedCentralizer (MonoidHom.id G) (j γ))]
    [BorelSpace (twistedCentralizer (MonoidHom.id G) (j γ))]
    [MeasurableSpace (twistedCentralizer (MonoidHom.id H) γ)]
    [BorelSpace (twistedCentralizer (MonoidHom.id H) γ)]
    {μS : Measure (twistedCentralizer (MonoidHom.id G) (j γ))} [μS.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μS] [μS.IsOpenPosMeasure]
    {μT : Measure (twistedCentralizer (MonoidHom.id H) γ)} [μT.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μT] [μT.IsOpenPosMeasure]
    (hmap : μS.map Subtype.val = μT.map fun t : twistedCentralizer (MonoidHom.id H) γ => j t)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (j γ)))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (j γ)))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) γ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) γ))]
    {νS : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) (j γ)))}
    (hνS : IsCompatible (twistedCentralizer (MonoidHom.id G) (j γ)) μG μS νS)
    {νT : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) γ))}
    (hνT : IsCompatible (twistedCentralizer (MonoidHom.id H) γ) μH μT νT)
    (ω : G →* Circle) (hωc : Continuous ω)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (j γ), ω c = 1)
    (hωH : ∀ c ∈ twistedCentralizer (MonoidHom.id H) γ, (ω.comp j) c = 1)
    (hωK : ∀ κ ∈ K, ω κ = 1)
    (f : G → ℂ) (hfm : Measurable f) (hfK : ∀ κ ∈ K, ∀ x : G, f (κ⁻¹ * x * κ) = f x)
    (hsupp : ∀ g : G, f (g⁻¹ * j γ * g) ≠ 0 → ∃ h : H, ∃ κ ∈ K, g = j h * κ)
    (hint : Integrable (weightedOrbitFunction ω (j γ) hω f) νS) :
    weightedOrbitalIntegral ω (j γ) hω νS f =
      ((μG K).toReal / (μH (K.comap j)).toReal : ℝ) •
        weightedOrbitalIntegral (ω.comp j) γ hωH νT (fun x => f (j x)) := by
  let Φ : G → ℂ := fun x => (ω x : ℂ) * f (x⁻¹ * j γ * x)
  have hΦS : ∀ s : twistedCentralizer (MonoidHom.id G) (j γ), ∀ g, Φ (s.val * g) = Φ g := by
    intro s g
    have hs : ω s.val = 1 := hω s.val s.property
    have hconj := twistedConj_left_mul (MonoidHom.id G) (j γ) s g
    simp only [MonoidHom.id_apply] at hconj
    simp only [Φ, map_mul, hs, one_mul, hconj]
  have hΦT : ∀ t : twistedCentralizer (MonoidHom.id H) γ, ∀ h, Φ (j (t.val * h)) = Φ (j h) := by
    intro t h
    have hjt : j t.val ∈ twistedCentralizer (MonoidHom.id G) (j γ) := by
      rw [twistedCentralizer_eq_map hj.injective γ hjS]
      exact ⟨t.val, t.property, rfl⟩
    rw [map_mul]
    exact hΦS ⟨j t.val, hjt⟩ (j h)
  have hΦm : Measurable Φ := by
    have h1 : Measurable fun x : G => (ω x : ℂ) :=
      (continuous_subtype_val.comp hωc).measurable
    have h2 : Measurable fun x : G => x⁻¹ * j γ * x :=
      ((continuous_inv.mul continuous_const).mul continuous_id).measurable
    exact h1.mul (hfm.comp h2)
  have hΦK : ∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g := by
    intro g κ hκ
    have e : (g * κ)⁻¹ * j γ * (g * κ) = κ⁻¹ * (g⁻¹ * j γ * g) * κ := by group
    simp only [Φ, map_mul, hωK κ hκ, mul_one, e, hfK κ hκ]
  have hsuppΦ : ∀ g, Φ g ≠ 0 → ∃ h : H, ∃ κ ∈ K, g = j h * κ :=
    fun g hg => hsupp g (right_ne_zero_of_mul hg)
  have key := hνS.integral_descend_eq_of_rightInvariant j hj K hKo hKc
    (isClosed_twistedCentralizer_id γ) (twistedCentralizer_eq_map hj.injective γ hjS) hmap hνT
    Φ hΦm hΦS hΦK hsuppΦ hint hΦT
  have hL : weightedOrbitFunction ω (j γ) hω f =
      descend (twistedCentralizer (MonoidHom.id G) (j γ)) Φ hΦS := rfl
  have hR : weightedOrbitFunction (ω.comp j) γ hωH (fun x => f (j x)) =
      descend (twistedCentralizer (MonoidHom.id H) γ) (fun h => Φ (j h)) hΦT := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [weightedOrbitFunction_mk, descend_mk, Φ, MonoidHom.comp_apply, map_mul, map_inv]
  unfold weightedOrbitalIntegral
  rw [hL, hR]
  exact key

end Orbital

section Summary

/-- **Descent of integrals and weighted orbital integrals to a subgroup through a compact open
subgroup.** Let `j : H →* G` be a closed embedding of second countable, locally compact Hausdorff
groups with left-invariant measures `μG`, `μH` finite on compact sets (`μH` positive on open
sets), and `K` a compact open subgroup of `G`.

1. For a closed subgroup `T` of `H` with image `S = j(T)`, right-invariant measures `μS`, `μT`
   that correspond under `j`, compatible quotient measures `νS`, `νT`, and a measurable function
   `Φ` on `G`, left `S`-invariant, right `K`-invariant, supported in `j(H) K`, with integrable
   descent to `S \ G`: `∫_{S\G} Φ dνS = μG(K) μH(K ∩ H)⁻¹ ∫_{T\H} Φ ∘ j dνT`.
2. For `γ ∈ H` such that the centralizer of `j γ` in `G` lies in `j(H)`, a continuous character
   `ω` of `G` trivial on that centralizer and on `K`, and a measurable `f` on `G` invariant under
   conjugation by `K` with `f(g⁻¹ j(γ) g) ≠ 0` only for `g ∈ j(H) K`: if the weighted orbit
   integrand of `f` at `j γ` is integrable, then the weighted orbital integral of `f` at `j γ` is
   `μG(K) μH(K ∩ H)⁻¹` times the weighted orbital integral of `f ∘ j` at `γ` for the character
   `ω ∘ j`. -/
def WeightedOrbitalSubgroupDescentStatement : Prop :=
  (∀ {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
      [BorelSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
      {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
      [BorelSpace H] [SecondCountableTopology H] [T2Space H] [LocallyCompactSpace H]
      (j : H →* G), IsClosedEmbedding j →
      ∀ (μG : Measure G) [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
        (μH : Measure H) [μH.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μH]
        [μH.IsOpenPosMeasure] (K : Subgroup G), IsOpen (K : Set G) → IsCompact (K : Set G) →
      ∀ (S : Subgroup G) (T : Subgroup H), IsClosed (T : Set H) → S = T.map j →
      ∀ [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
        (μS : Measure S) [μS.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μS]
        [μS.IsOpenPosMeasure]
        (μT : Measure T) [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
        [μT.IsOpenPosMeasure],
      μS.map Subtype.val = μT.map (fun t : T => j t) →
      ∀ [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
        [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
        (νS : Measure (LeftQuotient S)) (νT : Measure (LeftQuotient T)),
      IsCompatible S μG μS νS → IsCompatible T μH μT νT →
      ∀ (Φ : G → ℂ), Measurable Φ → ∀ (hΦS : ∀ s : S, ∀ g, Φ (s.val * g) = Φ g),
      (∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g) →
      (∀ g, Φ g ≠ 0 → ∃ h : H, ∃ κ ∈ K, g = j h * κ) →
      Integrable (descend S Φ hΦS) νS →
      ∀ (hΦT : ∀ t : T, ∀ h, Φ (j (t.val * h)) = Φ (j h)),
      ∫ q, descend S Φ hΦS q ∂νS =
        ((μG K).toReal / (μH (K.comap j)).toReal : ℝ) •
          ∫ q, descend T (fun h => Φ (j h)) hΦT q ∂νT) ∧
  (∀ {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
      [BorelSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
      {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
      [BorelSpace H] [SecondCountableTopology H] [T2Space H] [LocallyCompactSpace H]
      (j : H →* G), IsClosedEmbedding j →
      ∀ (μG : Measure G) [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
        (μH : Measure H) [μH.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μH]
        [μH.IsOpenPosMeasure] (K : Subgroup G), IsOpen (K : Set G) → IsCompact (K : Set G) →
      ∀ (γ : H), (∀ c ∈ twistedCentralizer (MonoidHom.id G) (j γ), ∃ h : H, j h = c) →
      ∀ [MeasurableSpace (twistedCentralizer (MonoidHom.id G) (j γ))]
        [BorelSpace (twistedCentralizer (MonoidHom.id G) (j γ))]
        [MeasurableSpace (twistedCentralizer (MonoidHom.id H) γ)]
        [BorelSpace (twistedCentralizer (MonoidHom.id H) γ)]
        (μS : Measure (twistedCentralizer (MonoidHom.id G) (j γ))) [μS.IsMulRightInvariant]
        [IsFiniteMeasureOnCompacts μS] [μS.IsOpenPosMeasure]
        (μT : Measure (twistedCentralizer (MonoidHom.id H) γ)) [μT.IsMulRightInvariant]
        [IsFiniteMeasureOnCompacts μT] [μT.IsOpenPosMeasure],
      μS.map Subtype.val = μT.map (fun t : twistedCentralizer (MonoidHom.id H) γ => j t) →
      ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (j γ)))]
        [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) (j γ)))]
        [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) γ))]
        [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) γ))]
        (νS : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) (j γ))))
        (νT : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) γ))),
      IsCompatible (twistedCentralizer (MonoidHom.id G) (j γ)) μG μS νS →
      IsCompatible (twistedCentralizer (MonoidHom.id H) γ) μH μT νT →
      ∀ (ω : G →* Circle), Continuous ω →
      ∀ (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (j γ), ω c = 1)
        (hωH : ∀ c ∈ twistedCentralizer (MonoidHom.id H) γ, (ω.comp j) c = 1),
      (∀ κ ∈ K, ω κ = 1) →
      ∀ (f : G → ℂ), Measurable f → (∀ κ ∈ K, ∀ x : G, f (κ⁻¹ * x * κ) = f x) →
      (∀ g : G, f (g⁻¹ * j γ * g) ≠ 0 → ∃ h : H, ∃ κ ∈ K, g = j h * κ) →
      Integrable (weightedOrbitFunction ω (j γ) hω f) νS →
      weightedOrbitalIntegral ω (j γ) hω νS f =
        ((μG K).toReal / (μH (K.comap j)).toReal : ℝ) •
          weightedOrbitalIntegral (ω.comp j) γ hωH νT (fun x => f (j x)))

theorem weightedOrbitalSubgroupDescent : WeightedOrbitalSubgroupDescentStatement.{uG, uH} := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ j hj μG _ _ μH _ _ _ K hKo hKc S T hT hS _ _ _ _
      μS _ _ _ μT _ _ _ hmap _ _ _ _ νS νT hνS hνT Φ hΦm hΦS hΦK hsupp hint hΦT
    exact hνS.integral_descend_eq_of_rightInvariant j hj K hKo hKc hT hS hmap hνT Φ hΦm hΦS
      hΦK hsupp hint hΦT
  · intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ j hj μG _ _ μH _ _ _ K hKo hKc γ hjS _ _ _ _
      μS _ _ _ μT _ _ _ hmap _ _ _ _ νS νT hνS hνT ω hωc hω hωH hωK f hfm hfK hsupp hint
    exact weightedOrbitalIntegral_eq_of_compactOpen j hj K hKo hKc γ hjS hmap hνS hνT ω hωc hω
      hωH hωK f hfm hfK hsupp hint

end Summary

end Langlands.QuotientIntegration
