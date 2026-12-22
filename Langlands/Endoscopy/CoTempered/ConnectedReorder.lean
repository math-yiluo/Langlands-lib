import Langlands.Representation.Aubert.Twisted.ConnectedLength
import Langlands.Representation.Plancherel.StandardIntertwiningGroupTransport
import Langlands.Representation.Plancherel.StandardIntertwiningModulus
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Endoscopy.CoTempered.MatchedReorder

/-! # Standard integrals through the open subgroup containing the radicals -/

noncomputable section
open CategoryTheory MeasureTheory
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.ConnectedReorder
open Aubert.General Aubert.Twisted.IndexTwo Induction Plancherel Plancherel.StandardIntertwining
  HarmonicAnalysis QuotientIntegration

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} [LocallyCompactSpace K.toSubgroup]
  [NonarchimedeanGroup K.toSubgroup] {M : Subgroup G} (R S : Parabolic K M)
  (A : SmoothRep.{0,g,r} ℂ M)

abbrev restrict (K : OpenSubgroup G) (A : SmoothRep.{0,g,r} ℂ M) :=
  SmoothRep.pullback (leviIntersection K.toSubgroup M)
    (SmoothRep.restrictSubgroup (K.toSubgroup.subgroupOf M) A)

omit [NonarchimedeanGroup K.toSubgroup] in
private theorem half (m : M.subgroupOf K.toSubgroup) :
    HaarModulus.closedHalfCharacter (R.U.subgroupOf K.toSubgroup)
      (R.closed.preimage continuous_subtype_val) _ R.dec₀.levi_le_normalizer m =
    HaarModulus.closedHalfCharacter R.U R.closed M R.dec.levi_le_normalizer
      (leviIntersection K.toSubgroup M m).val := by
  unfold HaarModulus.closedHalfCharacter Jacquet.complexCharacter Jacquet.positiveHalfCharacter
  simp only [MonoidHom.comp_apply]
  have e := closedNormalizerCharacter_subgroupOf (M := K.toSubgroup) K.isClosed R.closed
    R.inside (m : K.toSubgroup) (R.dec.levi_le_normalizer m.2)
  exact congrArg (fun x => (Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom)
    ((Units.map NNReal.sqrtHom.toMonoidHom) x)) e

local notation "cR" => R.closed.preimage continuous_subtype_val
local notation "cS" => S.closed.preimage continuous_subtype_val
local notation "I" => (DynamicNormalization.leviTwistedInductionFunctor R.dec R.closed).obj A
local notation "I₀" => (DynamicNormalization.leviTwistedInductionFunctor R.dec₀ cR).obj (restrict K A)

private theorem inducing :
    leviInflatedInducingRepresentation R.dec₀ cR (restrict K A) =
    openSubgroupInducingRepresentation R.P K (leviInflatedInducingRepresentation R.dec R.closed A) := by
  apply MonoidHom.ext
  intro p
  change (HaarModulus.closedHalfCharacter _ _ _ R.dec₀.levi_le_normalizer
    (R.dec₀.projection p) : ℂ) •
      A.representation (leviIntersection K.toSubgroup M (R.dec₀.projection p)).val =
    (HaarModulus.closedHalfCharacter _ _ _ R.dec.levi_le_normalizer
      (R.dec.projection (K.toSubgroup.subtype.subgroupComap R.P p)) : ℂ) •
      A.representation (R.dec.projection (K.toSubgroup.subtype.subgroupComap R.P p))
  rw [R.projection, half]

/-- Restrict the translate by an arbitrary point of the full group. -/
theorem section_at (f : I) (x : G) : ∃ f₀ : I₀, ∀ y : K.toSubgroup,
    eval _ (leviInflatedInducingRepresentation R.dec₀ cR (restrict K A)) f₀ y =
      eval _ (leviInflatedInducingRepresentation R.dec R.closed A) f (y.val * x) := by
  change ∃ f₀ : SmoothFunctions (R.P.subgroupOf K.toSubgroup)
    (leviInflatedInducingRepresentation R.dec₀ cR (restrict K A)), ∀ y : K.toSubgroup, _
  rw [inducing]
  exact ⟨openSubgroupInductionRestrict R.P K _ ((I).representation x f), fun _ => rfl⟩

abbrev innerQuotient := QuotientSpace (U := R.U.subgroupOf K.toSubgroup)
  (S.U.subgroupOf K.toSubgroup)
abbrev outerQuotient := QuotientSpace (U := R.U) S.U

/-- The entire quotient is already visible on the open subgroup. -/
def quotient : innerQuotient R S ≃ₜ outerQuotient R S :=
  leftQuotientHomeomorph (subgroupOfContinuousEquiv S.inside) _ _ (fun _ => Iff.rfl)

section
variable [MeasurableSpace (innerQuotient R S)] [BorelSpace (innerQuotient R S)]
  [MeasurableSpace (outerQuotient R S)] [BorelSpace (outerQuotient R S)]
  (ν₀ : Measure (innerQuotient R S)) (ν : Measure (outerQuotient R S))

theorem full (hν : MeasurePreserving (quotient R S) ν₀ ν)
    (h : domain R.dec₀ cR (S.U.subgroupOf K.toSubgroup) (restrict K A) ν₀ = ⊤) :
    domain R.dec R.closed S.U A ν = ⊤ := by
  apply eq_top_iff.mpr
  intro f _
  simp only [domain, Submodule.mem_iInf, Submodule.mem_comap,
    SmoothWeakIntegral.mem_integrableSubmodule]
  intro x
  obtain ⟨f₀, hf₀⟩ := section_at R A f x
  obtain ⟨J, hJ⟩ := (mem_domain R.dec₀ cR (S.U.subgroupOf K.toSubgroup)
    (restrict K A) ν₀ f₀).mp (by rw [h]; trivial)
  refine ⟨J 1, ?_⟩
  apply (SmoothWeakIntegral.hasIntegral_measurePreserving_equiv_iff
    (quotient R S).toMeasurableEquiv hν _ _).mpr
  have he : integrand R.dec R.closed S.U A x f ∘ (quotient R S) =
      integrand R.dec₀ cR (S.U.subgroupOf K.toSubgroup) (restrict K A) 1 f₀ := by
    funext q
    induction q using Quotient.inductionOn with
    | h v =>
      rw [integrand_mk, mul_one, hf₀]
      rfl
  refine (congrArg (fun z : innerQuotient R S → A =>
    SmoothWeakIntegral.HasIntegral A.representation ν₀ z (J 1)) he).mpr ?_
  intro ℓ
  refine hJ 1 ⟨ℓ.val, ?_⟩
  let i := (K.toSubgroup.subgroupOf M).subtype.comp (leviIntersection K.toSubgroup M).toMonoidHom
  change IsSmoothVector (Representation.dual (A.representation.comp i)) ℓ.val
  rw [dual_comp_monoidHom]
  exact isSmoothVector_comp i
    (continuous_subtype_val.comp (leviIntersection K.toSubgroup M).continuous) ℓ.property
end

variable [MeasurableSpace ((R.U.subgroupOf K.toSubgroup).subgroupOf (S.U.subgroupOf K.toSubgroup))]
  [BorelSpace ((R.U.subgroupOf K.toSubgroup).subgroupOf (S.U.subgroupOf K.toSubgroup))]
  [MeasurableSpace (R.U.subgroupOf S.U)] [BorelSpace (R.U.subgroupOf S.U)]

/-- The identity on the connected Levi extends by positivity of all
three Haar characters and finite index of the open normal subgroup. -/
theorem squared [K.toSubgroup.Normal] [K.toSubgroup.FiniteIndex]
    (h : SquaredModulusCompatibility R.dec₀ cR S.dec₀ cS) :
    SquaredModulusCompatibility R.dec R.closed S.dec S.closed := by
  apply (squaredModulusCompatibility_iff _ _ _ _).mpr
  intro m
  have h₀ (x : M) (hx : x.val ∈ K.toSubgroup) :
      (HaarModulus.closedRestrictCharacter R.U R.closed M R.dec.levi_le_normalizer x : ℝ≥0) *
        (HaarModulus.closedRestrictCharacter S.U S.closed M S.dec.levi_le_normalizer x : ℝ≥0) =
      (HaarModulus.closedRestrictCharacter (R.U ⊓ S.U) (R.closed.inter S.closed) M
        (levi_le_normalizer_intersection R.dec S.dec) x : ℝ≥0) ^ 2 := by
    let y : M.subgroupOf K.toSubgroup := ⟨⟨x.val, hx⟩, x.property⟩
    have eq := (squaredModulusCompatibility_iff R.dec₀ cR S.dec₀ cS).mp h y
    have eR := closedNormalizerCharacter_subgroupOf (M := K.toSubgroup) K.isClosed R.closed
      R.inside (y : K.toSubgroup) (R.dec.levi_le_normalizer x.2)
    have eS := closedNormalizerCharacter_subgroupOf (M := K.toSubgroup) K.isClosed S.closed
      S.inside (y : K.toSubgroup) (S.dec.levi_le_normalizer x.2)
    have eI := closedNormalizerCharacter_subgroupOf (M := K.toSubgroup) K.isClosed
      (R.closed.inter S.closed) (inf_le_left.trans R.inside) (y : K.toSubgroup)
      (levi_le_normalizer_intersection R.dec S.dec x.2)
    exact (congrArg₂ (fun a b : ℝ≥0ˣ => (a : ℝ≥0) * (b : ℝ≥0)) eR eS).symm.trans
      (eq.trans (congrArg (fun a : ℝ≥0ˣ => (a : ℝ≥0) ^ 2) eI))
  have hp := h₀ (m ^ K.toSubgroup.index) (K.toSubgroup.pow_index_mem m.val)
  rw [map_pow, map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← mul_pow, pow_right_comm] at hp
  exact (pow_left_inj₀ zero_le zero_le
    (Subgroup.FiniteIndex.index_ne_zero (H := K.toSubgroup))).mp hp

section
open MeasureTheory.Measure GenericIntertwining

abbrev chart (D : LeviParabolic M) (inside : D.N ≤ K.toSubgroup)
    (dec : IsSemidirectDecomposition (D.P.subgroupOf K.toSubgroup)
      (M.subgroupOf K.toSubgroup) (D.N.subgroupOf K.toSubgroup)) :
    Aubert.Twisted.IndexTwo.Parabolic K M :=
  ⟨D.P, D.N, D.split, D.closed, inside, dec⟩

variable [T2Space G] [K.toSubgroup.Normal] [K.toSubgroup.FiniteIndex]
  {D E : GenericIntertwining.Parabolic G} (w : Lift D E)
  (inside : D.N ≤ K.toSubgroup) (inside' : w.pullback.N ≤ K.toSubgroup)
  (dec : IsSemidirectDecomposition (D.P.subgroupOf K.toSubgroup)
    (D.M.subgroupOf K.toSubgroup) (D.N.subgroupOf K.toSubgroup))
  (dec' : IsSemidirectDecomposition (w.pullback.P.subgroupOf K.toSubgroup)
    (D.M.subgroupOf K.toSubgroup) (w.pullback.N.subgroupOf K.toSubgroup))
  [MeasurableSpace w.domain] [MeasurableSpace w.pullback.N] [BorelSpace w.pullback.N]
  [MeasurableSpace (D.N.subgroupOf w.pullback.N)] [BorelSpace (D.N.subgroupOf w.pullback.N)]
  [MeasurableSpace ((D.N.subgroupOf K.toSubgroup).subgroupOf (w.pullback.N.subgroupOf K.toSubgroup))]
  [BorelSpace ((D.N.subgroupOf K.toSubgroup).subgroupOf (w.pullback.N.subgroupOf K.toSubgroup))]
  [MeasurableSpace (QuotientSpace (U := D.N) w.pullback.N)]
  [BorelSpace (QuotientSpace (U := D.N) w.pullback.N)]
  [MeasurableSpace (QuotientSpace (U := D.N.subgroupOf K.toSubgroup)
    (w.pullback.N.subgroupOf K.toSubgroup))]
  [BorelSpace (QuotientSpace (U := D.N.subgroupOf K.toSubgroup)
    (w.pullback.N.subgroupOf K.toSubgroup))]

/-- Both reorderings from the standard integral on the open subgroup.
Only the original inducing representation needs a convergence check. -/
def matched (src : IsUnimodularModulus D.N D.closed)
    (tgt : IsUnimodularModulus w.pullback.N w.pullback.closed)
    (ν : Measure (QuotientSpace (U := D.N) w.pullback.N))
    [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (μ : Measure w.pullback.N) (ι : Measure (D.N.subgroupOf w.pullback.N))
    [IsHaarMeasure μ] [μ.Regular] [IsMulRightInvariant μ]
    [IsHaarMeasure ι] [ι.Regular] [IsMulRightInvariant ι]
    (compat : IsCompatible (D.N.subgroupOf w.pullback.N) μ ι ν)
    (closed : IsClosed (D.M : Set G))
    (π : SmoothRep.{0,g,r} ℂ D.M)
    (ν₀ : Measure (QuotientSpace (U := D.N.subgroupOf K.toSubgroup)
      (w.pullback.N.subgroupOf K.toSubgroup)))
    (hν : MeasurePreserving (quotient (chart D.toLevi inside dec)
      (chart w.pullback inside' dec')) ν₀ ν)
    (sq : SquaredModulusCompatibility dec (D.closed.preimage continuous_subtype_val)
      dec' (w.pullback.closed.preimage continuous_subtype_val))
    (conv : domain dec (D.closed.preimage continuous_subtype_val) (w.pullback.N.subgroupOf K.toSubgroup)
      (restrict K π) ν₀ = ⊤)
    (τ : Representation ℂ D.M π) (smooth : IsSmooth τ) (Φ : τ.Equiv π.representation)
    (c : ℂ) (hc : c ≠ 0) : MatchedReorder w π :=
  let R := chart D.toLevi inside dec
  let S := chart w.pullback inside' dec'
  MatchedReorder.ofFull (w := w) (π := π) src tgt ν μ ι compat closed (squared R S sq)
    (full R S π ν₀ ν hν conv) τ smooth Φ c hc

end

end Langlands.Endoscopy.CoTempered.MainDiagram.ConnectedReorder
