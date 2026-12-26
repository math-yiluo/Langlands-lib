import Langlands.Endoscopy.GenericIntertwining.PositivePresentation

/-! # Specialization from the germ of one unnormalized entry -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

open RationalWeyl

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E : Parabolic G} {w : Lift D E} {K : Subgroup G}

/-- Returning the pulled integral to the Weyl target recovers the given map. -/
theorem Lift.entry_iff {σ : Representation ℂ D.M V} (L : SameLeviFamily D.M σ)
    (J : (D.ind σ).IntertwiningMap (E.ind (w.act σ))) :
    L D.toLevi w.pullback = w.toLeviIntegral J ↔
      J = w.normalizedOperator σ L 1 := by
  constructor
  · intro h
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change J f = (1 : ℂ) • (w.transports_pullback.conjugator.left σ) (L D.toLevi w.pullback f)
    rw [h, one_smul]
    exact ((w.transports_pullback.conjugator.left σ).apply_symm_apply (J f)).symm
  · intro h
    rw [h]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change _ = (w.transports_pullback.conjugator.left σ).symm
      ((1 : ℂ) • (w.transports_pullback.conjugator.left σ) (L D.toLevi w.pullback f))
    rw [one_smul, Representation.Equiv.symm_apply_apply]
    rfl

variable [MeasurableSpace G] {π : ℂ → Representation ℂ D.M V}
    {S : Set (LeviParabolic D.M)} {L : ∀ z, SameLeviFamily D.M (π z)}
    {r : ℂ → LeviParabolic D.M → LeviParabolic D.M → ℂ}
    {R : SameLeviFamily D.M (π 0)} {κ c a : ℂ → ℂ} {s : ℂ}

/-- Identification on the punctured germ of the ordered entry with the
unnormalized Weyl operator returned to the common Levi. -/
def Lift.EntryGerm (w : Lift D E) (π : ℂ → Representation ℂ D.M V)
    (L : ∀ z, SameLeviFamily D.M (π z))
    (J : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z D.toLevi w.pullback = w.toLeviIntegral (J z)

/-- The dense open normalization law at zero involves only the selected entry.
The coefficient equation can hold near a different point of the Jacquet line. -/
theorem Lift.JacquetLine.whittaker_of_entry
    {J : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    (y : w.JacquetLine K π) (hw : w.rep ∈ K) (h₁ : D.toLevi ∈ S) (h₂ : w.pullback ∈ S)
    (hL : w.EntryGerm π L J)
    (hs : s ∈ y.S) (hc : MeromorphicOn c y.S)
    (he : ∃ᶠ z in 𝓝[≠] s, ∀ f : D.sections (π z),
      c z * (y.Ωw z).val (J z f) = (y.Ω z).val f)
    (hm : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hR : SameLeviFamily.IsNormalizedValue K S π L r 0 R)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * (κ z * (r z D.toLevi w.pullback)⁻¹) = 1) :
    w.WhittakerEquation (π 0) (w.normalizedOperator (π 0) R (κ 0)) (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨B, ha, hb, U, hu, O, ho, _, hd, hn⟩ := hR
  let e := y.evaluations hw h₁ h₂ ha hκ (J := J) hm
  have ht : w.normalizedOperator (π 0) (B 0) (κ 0) = w.normalizedOperator (π 0) R (κ 0) := by
    unfold Lift.normalizedOperator
    rw [hb _ h₁ _ h₂]
  rw [← ht]
  refine e.whittaker_of_frequent_scaling hs hc (fun f _ => he.mono fun z hz => hz (f z)) ?_ hp
  unfold Lift.EntryGerm at hL
  refine ((frequent_open hu ho hd).and_eventually (hL.and hr)).mono ?_
  rintro z ⟨hz, hJ, heq⟩ f
  rw [(Lift.entry_iff (L z) (J z)).mp hJ,
    normalized_smul (B z) (L z) _ _ (hn z hz _ h₁ _ h₂) f, ← mul_smul, heq, one_smul]

/-- A residual Jacquet line only needs to identify the germ after translation
to the original source. No normalized value on the residual source is used. -/
theorem Conjugator.exceptional_of_entry (ε : Conjugator D E) (u₀ : Lift D D)
    (hε : ε.rep ∈ K) (hi : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    {J : ∀ z, (E.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual u₀).act (ε.toLift.act (π z))))}
    (y : (ε.residual u₀).JacquetLine K (fun z => ε.toLift.act (π z)))
    (hw : (ε.residual u₀).rep ∈ K) (h₁ : D.toLevi ∈ S) (h₂ : u₀.pullback ∈ S)
    (hL : u₀.EntryGerm π L (fun z => ε.translate u₀ (π z) (J z)))
    (hs : s ∈ y.S) (hc : MeromorphicOn c y.S)
    (he : ∃ᶠ z in 𝓝[≠] s, ∀ f : E.sections (ε.toLift.act (π z)),
      c z * (y.Ωw z).val (J z f) = (y.Ω z).val f)
    (hm : ∀ f : ∀ z, E.sections (ε.toLift.act (π z)),
      Flat E K (fun z => ε.toLift.act (π z)) f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hR : SameLeviFamily.IsNormalizedValue K S π L r 0 R)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * (κ z * (r z D.toLevi u₀.pullback)⁻¹) = 1) :
    u₀.ExceptionalEquation ε (π 0) (u₀.normalizedOperator (π 0) R (κ 0))
      (y.Ω 0) (ε.target u₀ (π 0) (y.Ωw 0)) := by
  have hu : u₀.rep ∈ K := by
    have h := K.mul_mem hw hε
    change u₀.rep * ε.rep⁻¹ * ε.rep ∈ K at h
    rwa [inv_mul_cancel_right] at h
  refine ε.exceptional_of_jacquetBack u₀ y hε hi _ hs hc he hm ?_
  intro t ht hc' he' hm'
  exact t.whittaker_of_entry hu h₁ h₂ hL ht hc' he' hm' hp hR hκ hr

end Langlands.Endoscopy.GenericIntertwining
