import Langlands.Endoscopy.GenericIntertwining.UnramifiedGallery
import Langlands.Endoscopy.GenericIntertwining.CurveSpecialization

/-! # The gallery comparison for the jointly normalized operator -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily Whittaker

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K U K' : Subgroup G} {χ : U →* ℂˣ} {D P : Parabolic G} {w : Lift D P}
    [LocallyCompactSpace D.M] {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {σ : SignedPermutation m}
    {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {x : PairAssembly.{u,u} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w d l k ι η} {J : ∀ s, SameLeviFamily D.M (unramifiedTwist π A q s)}

namespace PairAssembly.WeylWeights

/-- Arthur's factor before restriction to the line. -/
def jointNormalizer (W : x.WeylWeights w d l k ι η) (s : ι → ℂ) :=
  normalizingFactor W.std D.M W.constants.conventions
    (frameWeightData W.frame W.L W.wt W.pair W.cont) s

/-- Take the joint value at the origin, written as `W.twist 0` to keep
the inducing space literally the same as for the line operator. -/
def jointOperator (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : Representation ℂ D.M V) (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ)
    (J : ∀ s, SameLeviFamily D.M (unramifiedTwist π A q s)) :
    (D.ind (W.twists π A q 0)).IntertwiningMap (P.ind (w.act (W.twists π A q 0))) :=
  w.normalizedOperator (W.twists π A q 0)
    (normalizedValue K (parabolicsWithLevi W.std D.M) (unramifiedTwist π A q) J W.jointNormalizer
      (W.twist 0)) W.base

namespace UnramifiedGallery
variable [SecondCountableTopology G] (C : W.UnramifiedGallery K π A q J U χ)
    {Q R : LeviParabolic D.M}

local notation "S" => parabolicsWithLevi W.std D.M
local notation "ρ" => W.twists π A q

include C in
private theorem exponent_ne (hQ : Q ∈ S) {β : Weight W.n}
    (hb : β ∈ nilradicalWeights W.frame W.L Q.P) : blockExponent W.wt β W.direction ≠ 0 := by
  by_cases hp : β ∈ positiveWeights W.L
  · exact (C.gallery.centered β hp).1
  have hD := (framed_membership w W.source W.target).1
  have hh := W.opposite_of_signed (Q := Q) (R := D.toLevi) (C.chambers Q hQ) (C.chambers _ hD)
  have hn : β ∉ nilradicalWeights W.frame W.L D.P := W.source_weights.symm ▸ hp
  have hβ := (Finset.mem_sdiff.mp ((hh β).mp (Finset.mem_sdiff.mpr ⟨hb, hn⟩))).1
  change -β ∈ nilradicalWeights W.frame W.L D.P at hβ
  rw [W.source_weights] at hβ
  have hi := (C.gallery.centered (-β) hβ).1
  simpa only [blockExponent, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    ne_eq, neg_eq_zero] using hi

include C in
/-- The reciprocal factor is continuous in all variables at nearby
punctured line points, for every ordered chamber pair. -/
theorem continuous_inverse (hQ : Q ∈ S) (hR : R ∈ S) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt (fun s => (W.jointNormalizer s Q R)⁻¹) (W.twist z) := by
  let B := nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P
  let f (β : Weight W.n) (t : ℂ) := (rankOneFactor W.constants.conventions (W.pair β) (W.cont β) t)⁻¹
  have hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ β ∈ B,
      ContinuousAt (f β) (blockExponent W.wt β (W.twist z)) := by
    refine (eventually_all_finset _).mpr fun β hb => ?_
    have he := C.exponent_ne hQ (Finset.mem_sdiff.mp hb).1
    have hm : MeromorphicAt (f β) 0 :=
      (rankOneFactor_meromorphic W.constants.conventions (W.pair β) (W.cont β) 0).inv
    exact (W.exponent_tendsto he).eventually hm.eventually_continuousAt
  filter_upwards [hc] with z hz
  have hv (β : Weight W.n) : Continuous (blockExponent W.wt β) := by
    unfold blockExponent
    fun_prop
  simp only [jointNormalizer, normalizingFactor_frameWeightData W.partition _ _ _ _ _ hQ hR,
    ← Finset.prod_inv_distrib]
  exact tendsto_finsetProd (f := fun β s => f β (blockExponent W.wt β s))
    (a := fun β => f β (blockExponent W.wt β (W.twist z))) B
    fun β hb => (hz β hb).comp (hv β).continuousAt

include C in
theorem joint_entry (h : ∃ B, IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer 0 B)
    (hQ : Q ∈ S) (hR : R ∈ S) :
    normalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer (W.twist 0) Q R =
      normalizedValue K S ρ (fun z => J (W.twist z)) W.normalizer 0 Q R := by
  have hB : IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer (W.twist 0)
      (normalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer (W.twist 0)) := by
    rw [show W.twist 0 = 0 from funext fun _ => mul_zero _]
    unfold normalizedValue
    rw [dite_eq_left h]
    obtain ⟨B, ha, hb, rest⟩ := h.choose_spec
    refine ⟨B, ha, ?_, rest⟩
    intro Q hQ R hR
    rw [hb Q hQ R hR, extendByZero, ite_eq_left ⟨hQ, hR⟩]
  exact hB.eq_along C.gallery.normalized C.entries hQ hR (C.continuous_inverse hQ hR)

include C in
theorem joint_eq (h : ∃ B, IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer 0 B) :
    W.jointOperator K π A q J = W.ambientOperator K ρ (fun z => J (W.twist z)) := by
  obtain ⟨hs, ht⟩ := framed_membership w W.source W.target
  unfold jointOperator ambientOperator Lift.normalizedOperator
  rw [C.joint_entry h hs ht]

/-- Ordinary comparison for independently continued Jacquet functionals. -/
theorem joint_ordinary_iff (y : w.JacquetLine K' ρ) (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hv : ∃ B, IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer 0 B)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' 1) (t : C.gallery.target.WindowChange y.right K' w.rep) :
    w.WhittakerEquation (ρ 0) (W.jointOperator K π A q J) (y.Ω 0) (y.Ωw 0) ↔
      t.ratio y.ωw = s.ratio y.ω := by
  rw [C.joint_eq hv]
  exact CellGallery.ordinary_iff_ratios y C.gallery h hl he hL s t

/-- In the exceptional branch the joint value is taken for the original
self-lift. Only the Jacquet line starts on the conjugated source. -/
theorem joint_exceptional_iff {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} (ε : Conjugator D P')
    (y : (ε.residual w₀).JacquetLine K' (fun z => ε.toLift.act (W.twists π A q z)))
    (C : W.UnramifiedGallery K π A q J y.U y.ρ)
    (hv : ∃ B, IsNormalizedValue K (parabolicsWithLevi W.std D.M)
      (unramifiedTwist π A q) J W.jointNormalizer 0 B)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.gallery.source.WindowChange y.left K' ε.rep)
    (t : C.gallery.target.WindowChange y.right K' w₀.rep) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.jointOperator K π A q J)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) ↔ t.ratio y.ωw = s.ratio y.ω := by
  rw [C.joint_eq hv]
  exact CellGallery.exceptional_iff_ratios ε y C.gallery h hl he hL s t

end UnramifiedGallery
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
