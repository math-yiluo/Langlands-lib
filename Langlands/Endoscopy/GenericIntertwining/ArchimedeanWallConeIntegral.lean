import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallReverse
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSimultaneous
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives

/-! # Multiplication of integral formulas on translated inversion cones -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean Wall
open _root_.MeasureTheory Set

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual} {r : ℂ → S.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind S δ (r z))}

theorem NoCancellation.reverse (hn : a.NoCancellation b) :
    b.inverseLift.NoCancellation a.inverseLift := by
  intro β hβ
  change 0 < β (b.split S.regularElement)
  rcases (S.isRoot_apply_regularElement_ne_zero (b.inverseLift.isRoot_split hβ.1.1)).lt_or_gt
    with h | h
  · exact ((hn β ⟨hβ.1, h⟩).not_gt hβ.2).elim
  exact h

theorem NoCancellation.cones (hn : a.NoCancellation b) (m : Product a b w)
    {c : ℝ} {ν : P.ComplexDual} (hν : ν ∈ w.inversionCone c) :
    ν ∈ a.inversionCone c ∧ a.parameter ν ∈ b.inversionCone c := by
  constructor
  · intro α hα X hX
    apply hν α _ X hX
    refine ⟨hα.1, ?_⟩
    rw [m.split_eq]
    have h : -a.split.dualMap α ∈ a.inverseLift.inversions := by
      refine ⟨⟨Q.isRoot_neg (a.inverseLift.isRoot_split hα.1.1), neg_pos.mpr hα.2⟩, ?_⟩
      change -α (a.split (a.split.symm P.regularElement)) < 0
      rw [LinearEquiv.apply_symm_apply]
      exact neg_lt_zero.mpr hα.1.2
    exact neg_pos.mp (hn.reverse _ h)
  · intro β hβ X hX
    exact hν _ ((Product.noCancellation_iff m).mp hn (mem_image_of_mem _ hβ)) _
      (a.traceDual_split hX)

theorem inversionCone_mono (a : WeylLift P Q) {c c' : ℝ} (h : c ≤ c') :
    a.inversionCone c' ⊆ a.inversionCone c :=
  fun _ hν α hα X hX => h.trans_lt (hν α hα X hX)

variable [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
  {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}

/-- Agreement with an actual integral sufficiently deep in the inversion cone,
allowing equal target data to be written in different ways. -/
structure ConeIntegral (a : WeylLift P Q) [MeasurableSpace a.domain] (μ : Measure a.domain)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) : Prop where
  act : a.act σ = τ
  parameter : ∀ z, a.parameter (p z) = q z
  integral : ∃ c, ∀ z, p z ∈ a.inversionCone c →
    a.Realizes μ (identify act.symm (parameter z).symm (A z))

theorem ConeIntegral.realizes {J : ∀ z, a.Operator σ (p z)}
    (h : a.ConeIntegral μ J) : ∃ c, ∀ z, p z ∈ a.inversionCone c → a.Realizes μ (J z) :=
  h.integral

omit [MeasurableSpace a.domain] in
private theorem unidentify {ν : P.ComplexDual} {ω : Q.ComplexDual}
    (hτ : a.act σ = τ) (hω : a.parameter ν = ω) (J : a.Operator σ ν) :
    identify hτ.symm hω.symm (identify hτ hω J) = J := by
  subst τ ω
  rfl

omit [MeasurableSpace a.domain] in
theorem ConeIntegral.realizes_returning [MeasurableSpace a.inverseLift.domain]
    {ζ : Measure a.inverseLift.domain}
    {J : ∀ z, a.inverseLift.Operator (a.act σ) (a.parameter (p z))}
    (h : a.inverseLift.ConeIntegral ζ (fun z => a.returning (J z))) :
    ∃ c, ∀ z, a.parameter (p z) ∈ a.inverseLift.inversionCone c → a.inverseLift.Realizes ζ (J z) := by
  obtain ⟨c, hc⟩ := h.integral
  refine ⟨c, fun z hz => ?_⟩
  have he := hc z hz
  rw [returning, unidentify] at he
  exact he

theorem ConeIntegral.saturated [BorelSpace a.domain] [IsFiniteMeasureOnCompacts μ]
    (J : a.Continuation σ μ) (hσ : σ.IsUnitary) {H : P.splitPart} (hf : a.HeightAlong H)
    (hμ : a.MeasureLaw μ) : a.ConeIntegral μ (fun z => J.saturatedValue hσ hf (p z)) := by
  obtain ⟨c, hc⟩ := a.exists_integrable_inversionCone hμ a.hasOppositeRepresentatives
  exact ⟨rfl, fun _ => rfl, c, fun _ hz => J.realizes_saturatedValue hσ hf (hc hz)⟩

omit [MeasurableSpace a.domain] in
theorem ConeIntegral.saturated_returning [MeasurableSpace a.inverseLift.domain]
    [BorelSpace a.inverseLift.domain] {ζ : Measure a.inverseLift.domain}
    [IsFiniteMeasureOnCompacts ζ] (J : a.inverseLift.Continuation (a.act σ) ζ)
    (hσ : σ.IsUnitary) {H : P.splitPart} (hb : a.inverseLift.HeightAlong (a.split.symm H))
    (hη : a.inverseLift.MeasureLaw ζ) :
    a.inverseLift.ConeIntegral ζ (fun z => a.returning
      (J.saturatedValue (fun g => hσ (a.levi g)) hb (a.parameter (p z)))) := by
  obtain ⟨c, hc⟩ := a.inverseLift.exists_integrable_inversionCone hη
    a.inverseLift.hasOppositeRepresentatives
  refine ⟨a.inverse_act σ, fun z => a.inverse_parameter (p z), c, fun z hz => ?_⟩
  rw [returning, unidentify]
  exact J.realizes_saturatedValue _ hb (hc hz)

omit [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain] in
private theorem act_comp (m : Product a b w) (hz : m.z = 1) :
    w.act σ = b.act (a.act σ) := by
  cases σ with
  | mk E ρ hc =>
    unfold act HilbertRepresentation.comap
    congr 1
    ext g x
    exact congrArg (fun l => ρ l x) (show w.levi g = a.levi (b.levi g) by
      simpa only [hz, inv_one, mul_one, one_mul] using m.levi_eq g)

set_option maxHeartbeats 850000 in
theorem ConeIntegral.comp [SFinite μ] [SFinite η] [BorelSpace w.domain]
    [IsFiniteMeasureOnCompacts ξ] (hB : b.ConeIntegral η B) (hA : a.ConeIntegral μ A)
    (m : Product a b w) (hrep : w.rep = b.rep * a.rep) (hn : a.NoCancellation b)
    (hm : MeasurePreserving m.chart (μ.prod η) ξ) (hξ : w.MeasureLaw ξ) (hσ : σ.IsUnitary) :
    w.ConeIntegral ξ (fun z => (B z).comp (A z)) := by
  obtain ⟨hτ, hq, c, hc⟩ := hA
  obtain ⟨hδ, hr, d, hd⟩ := hB
  replace hq := funext hq
  replace hr := funext hr
  subst δ r τ q
  have hz : m.z = 1 := by
    apply Subtype.ext
    exact mul_left_cancel ((m.rep.symm.trans hrep).trans (mul_one _).symm)
  have hp (z : ℂ) : w.parameter (p z) = b.parameter (a.parameter (p z)) :=
    DFunLike.ext _ _ fun X => congrArg (p z) (m.split_eq X)
  obtain ⟨e, he⟩ := w.exists_integrable_inversionCone hξ w.hasOppositeRepresentatives
  refine ⟨act_comp m hz, hp, max (max c d) e, fun z h => ?_⟩
  obtain ⟨hu, hv⟩ := hn.cones m (w.inversionCone_mono (le_max_left _ _) h)
  have ha : a.Realizes μ (A z) := hc z (a.inversionCone_mono (le_max_left _ _) hu)
  have hb : b.Realizes η (B z) := hd z (b.inversionCone_mono (le_max_right _ _) hv)
  have hi := w.realizes_initialOperator hσ hξ (ν := p z)
    (interior_subset (s := {ν | Integrable (w.weight ν) ξ})
      (he (w.inversionCone_mono (le_max_right _ _) h)))
  have hj := m.eq_align_comp hm ha hb hi
  intro F g
  refine ⟨(hi F g).1, (hi F g).2.trans ?_⟩
  rw [hj, eq_of_heq (identify_apply (act_comp (σ := σ) m hz).symm (hp z).symm
    ((B z).comp (A z)) F)]
  simp only [Representation.IntertwiningMap.comp_apply, Product.align_apply, hz, inv_one, map_one]
  rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
