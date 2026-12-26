import Langlands.Stabilization.Ordinary.Spectral.SphericalFibres
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Recovering continuous inducing weights before taking the transpose at a constituent. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

open MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical ENNReal

namespace Langlands.Stabilization.Ordinary.Spectral

open LeviInputs.Level
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)]
    (P : L.InducingFamilies.{0}) (N : S.Levi)

/-- Continuous weights on the full relative axes. Exceptional constituents
are retained in the transpose. -/
structure ContinuousInduction where
  weight : ∀ {M : S.Levi} (h : M ≤ N), P.disc M → L.RelativeTwists h → ℂ
  continuous : ∀ {M : S.Levi} (h : M ≤ N) ρ, Continuous (weight h ρ)

namespace ContinuousInduction

variable {P N} (A B' : ContinuousInduction P N) {M : S.Levi}

def Regular (h : M ≤ N) : Prop :=
  ∀ ρ : P.disc M, ∀ᵐ ξ ∂P.axis h,
    ∃ e : LeviSystem.WeylCosets h ≃ P.Occurrence N (P.branch h ρ ξ),
      ∀ w, S.weight N (e w).source * A.weight (e w).le (e w).rho (e w).twist =
        S.weight N M * A.weight h ρ ξ

def entry (π : L.Rep N) (x : P.Occurrence N π) : ℂ :=
  S.weight N x.source * A.weight x.le x.rho x.twist

def coefficient (π : L.Rep N) : ℂ := ∑' x, A.entry π x

def proper (π : L.Rep N) : ℂ :=
  ∑' x : ↥((InducingSum.diagonalSet P N π)ᶜ : Set _), A.entry π x.val

theorem generic (h : M ≤ N) (ρ : P.disc M) (ha : A.Regular h) :
    A.coefficient ∘ P.branch h ρ =ᵐ[P.axis h] A.weight h ρ := by
  filter_upwards [ha ρ] with ξ hξ
  obtain ⟨e, he⟩ := hξ
  let _ := Fintype.ofFinite (LeviSystem.WeylCosets h)
  rw [Function.comp_apply, coefficient, ← e.tsum_eq, tsum_fintype]
  calc
    _ = ∑ _w : LeviSystem.WeylCosets h, S.weight N M * A.weight h ρ ξ :=
      Finset.sum_congr rfl (fun w _ => he w)
    _ = A.weight h ρ ξ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        ← mul_assoc, LeviSystem.card_mul_weight h, one_mul]

theorem weight_eq (h : M ≤ N) (ρ : P.disc M)
    (ha : A.Regular h) (hb : B'.Regular h)
    (he : A.coefficient =ᵐ[P.induced h] B'.coefficient) : A.weight h ρ = B'.weight h ρ := by
  have := P.haar h
  have he' : ∀ᵐ π ∂P.induced h, A.coefficient π = B'.coefficient π := he
  rw [InducingFamilies.induced, Measure.ae_sum_iff] at he'
  have hp : A.coefficient ∘ P.branch h ρ =ᵐ[P.axis h] B'.coefficient ∘ P.branch h ρ :=
    ae_of_ae_map (P.measurable h ρ) (he' ρ)
  exact Measure.eq_of_ae_eq ((A.generic h ρ ha).symm.trans (hp.trans (B'.generic h ρ hb)))
    (A.continuous h ρ) (B'.continuous h ρ)

/-- Proper parts can be compared without using the measure of the diagonal. -/
theorem proper_eq
    (hr : ∀ {M : S.Levi} (h : M < N), A.Regular h.le ∧ B'.Regular h.le)
    (he : ∀ {M : S.Levi} (h : M < N), A.coefficient =ᵐ[P.induced h.le] B'.coefficient)
    (π : L.Rep N) : A.proper π = B'.proper π := by
  apply tsum_congr
  intro x
  have h : x.val.source < N := lt_of_le_of_ne x.val.le x.property
  exact congrArg (S.weight N x.val.source * ·) (congrFun
    (A.weight_eq B' x.val.le x.val.rho (hr h).1 (hr h).2 (he h)) x.val.twist)

private theorem unsmul {p : L.Rep N → Prop} (h : M ≤ N)
    (hs : ∀ᵐ π ∂P.part N M, p π) : ∀ᵐ π ∂P.induced h, p π := by
  rw [InducingFamilies.part, dite_eq_left h, ae_iff, Measure.smul_apply, smul_eq_mul,
    mul_eq_zero] at hs
  exact ae_iff.mpr (hs.resolve_left (S.measureWeight_ne_zero N M))

theorem induced_ae (he : A.coefficient =ᵐ[P.spectralMeasure N] B'.coefficient)
    (h : M ≤ N) : A.coefficient =ᵐ[P.induced h] B'.coefficient := by
  have hs : ∀ᵐ π ∂P.spectralMeasure N, A.coefficient π = B'.coefficient π := he
  rw [InducingFamilies.spectralMeasure, ← Measure.sum_fintype, Measure.ae_sum_iff] at hs
  exact unsmul h (hs M)

/-- A finite transpose bounds the number of twists of one inducing
representation that can have the given constituent. -/
theorem finite_twists (h : M ≤ N) (ρ : P.disc M) (π : L.Rep N) :
    {ξ | π ∈ P.constituents h ρ ξ ∧ Finite (P.Occurrence N π)}.Finite := by
  by_cases hf : Finite (P.Occurrence N π)
  · let X := {ξ | π ∈ P.constituents h ρ ξ ∧ Finite (P.Occurrence N π)}
    let e : X → P.Occurrence N π := fun ξ =>
      ⟨M, h, ρ, ξ.val, ⟨0, Multiset.count_pos.mpr ξ.property.1⟩⟩
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective e
    intro ξ η he
    simp only [e, InducingFamilies.Occurrence.mk.injEq, heq_eq_eq, true_and] at he
    exact Subtype.ext he.1
  · simp [hf]

/-- On a nonatomic proper axis, countably many discrete labels can
occur only on a null set of the generically finite transpose. -/
theorem avoids_diagonal (h : M ≤ N) (ρ : P.disc M)
    [NullSingletonClass (P.axis h)] (ha : A.Regular h) :
    ∀ᵐ ξ ∂P.axis h, P.branch h ρ ξ ∉ P.disc N := by
  have hn := Set.countable_iUnion fun π : P.disc N => (finite_twists h ρ π.val).countable
  filter_upwards [hn.ae_notMem (P.axis h), P.regular h ρ, ha ρ] with ξ hξ he hr
  obtain ⟨e, _⟩ := hr
  intro hd
  exact hξ (Set.mem_iUnion.mpr ⟨⟨_, hd⟩, by
    refine ⟨?_, Finite.of_equiv _ e⟩
    rw [he]
    exact Multiset.mem_singleton_self _⟩)

theorem off_diagonal (π : L.Rep N) (hn : π ∉ P.disc N) :
    A.proper π = A.coefficient π := by
  apply Subtype.val_injective.tsum_eq
  intro x _
  exact ⟨⟨x, fun hx => hn (InducingSum.mem_disc_of_diagonal N π x hx)⟩, rfl⟩

theorem generic_proper (h : M ≤ N) (ρ : P.disc M)
    [NullSingletonClass (P.axis h)] (ha : A.Regular h) :
    A.proper ∘ P.branch h ρ =ᵐ[P.axis h] A.weight h ρ := by
  refine Filter.EventuallyEq.trans ?_ (A.generic h ρ ha)
  filter_upwards [A.avoids_diagonal h ρ ha] with ξ hξ using A.off_diagonal _ hξ

def properMeasure (P : L.InducingFamilies.{0}) (N : S.Levi) : Measure (L.Rep N) :=
  ∑ M ∈ Finset.univ.erase N, P.part N M

theorem proper_weight_eq (h : M < N) (ρ : P.disc M)
    [NullSingletonClass (P.axis h.le)] (ha : A.Regular h.le) (hb : B'.Regular h.le)
    (he : A.proper =ᵐ[properMeasure P N] B'.proper) :
    A.weight h.le ρ = B'.weight h.le ρ := by
  have := P.haar h.le
  have hs : ∀ᵐ π ∂properMeasure P N, A.proper π = B'.proper π := he
  rw [properMeasure, ae_finsetSum_measure_iff] at hs
  have hi := unsmul h.le (hs M (Finset.mem_erase.mpr ⟨h.ne, Finset.mem_univ _⟩))
  rw [InducingFamilies.induced, Measure.ae_sum_iff] at hi
  have hp : A.proper ∘ P.branch h.le ρ =ᵐ[P.axis h.le] B'.proper ∘ P.branch h.le ρ :=
    ae_of_ae_map (P.measurable h.le ρ) (hi ρ)
  exact Measure.eq_of_ae_eq
    ((A.generic_proper h.le ρ ha).symm.trans (hp.trans (B'.generic_proper h.le ρ hb)))
    (A.continuous h.le ρ) (B'.continuous h.le ρ)

theorem proper_ext (hr : ∀ {M : S.Levi} (h : M < N), A.Regular h.le ∧ B'.Regular h.le)
    (hn : ∀ {M : S.Levi} (h : M < N), NullSingletonClass (P.axis h.le))
    (he : A.proper =ᵐ[properMeasure P N] B'.proper) : A.proper = B'.proper := by
  funext π
  apply tsum_congr
  intro x
  have h : x.val.source < N := lt_of_le_of_ne x.val.le x.property
  have := hn h
  exact congrArg (S.weight N x.val.source * ·) (congrFun
    (A.proper_weight_eq B' h x.val.rho (hr h).1 (hr h).2 he) x.val.twist)

variable (hr : ∀ {M : S.Levi} (h : M ≤ N), A.Regular h ∧ B'.Regular h)

include hr in

theorem entry_eq (he : A.coefficient =ᵐ[P.spectralMeasure N] B'.coefficient)
    (π : L.Rep N) : A.entry π = B'.entry π := by
  funext x
  rw [entry, entry, A.weight_eq B' x.le x.rho (hr x.le).1 (hr x.le).2 (A.induced_ae B' he x.le)]

include hr in
theorem coefficient_eq (he : A.coefficient =ᵐ[P.spectralMeasure N] B'.coefficient) :
    A.coefficient = B'.coefficient := by
  funext π
  rw [coefficient, coefficient, A.entry_eq B' hr he π]

include hr in
/-- Localized integral equalities with one almost everywhere nonvanishing
multiplier suffice. No continuity on the target representation set is needed. -/
theorem of_integrals (q : L.Rep N → ℂ) (hq : ∀ᵐ π ∂P.spectralMeasure N, q π ≠ 0)
    (ha : Integrable (fun π => A.coefficient π * q π) (P.spectralMeasure N))
    (hb : Integrable (fun π => B'.coefficient π * q π) (P.spectralMeasure N))
    (he : ∀ s, MeasurableSet s → P.spectralMeasure N s < ∞ →
      ∫ π in s, A.coefficient π * q π ∂P.spectralMeasure N =
      ∫ π in s, B'.coefficient π * q π ∂P.spectralMeasure N) :
    A.coefficient = B'.coefficient := by
  apply A.coefficient_eq B' hr
  filter_upwards [Integrable.ae_eq_of_forall_setIntegral_eq _ _ ha hb he, hq] with π hp hn
  exact mul_right_cancel₀ hn hp

attribute [local instance] OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

variable {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C)

theorem continuous_weight (h : M ≤ N) (ρ : P.disc M) [Finite (C.Fibre ρ)] :
    Continuous (D.weight h ρ) := by
  let _ := Fintype.ofFinite (C.Fibre ρ)
  unfold OutsideData.weight
  simp only [tsum_fintype]
  apply continuous_finsetSum
  intro σ _
  exact continuous_const.mul ((D.estimate h σ.val).1.continuous.comp (D.continuous h))

include D in
theorem null_axis (h : M ≤ N) (hn : Nontrivial (L.RelativeTwists h)) :
    NullSingletonClass (P.axis h) := by
  have := D.haar h
  have := (D.parameter h).injective.nontrivial
  constructor
  intro ξ
  have hz := measure_singleton (μ := (P.axis h).map (D.parameter h)) (D.parameter h ξ)
  have he : (D.parameter h) ⁻¹' {D.parameter h ξ} = {ξ} := by
    ext x
    exact (D.parameter h).injective.eq_iff
  rw [Measure.map_apply (D.parameter h).measurable (measurableSet_singleton _), he] at hz
  exact hz

variable (models : ∀ M < N, ∀ ρ : P.disc M, FibreModel (C.labels M) (C.classes M ρ))
    (profiles : ∀ M < N, (C.component M).FiniteProfiles t)
    (reg : ∀ (M : S.Levi) (h : M ≤ N) (ρ : P.disc M),
      ∀ᵐ ξ ∂P.axis h, D.Regular h ρ ξ (P.branch h ρ ξ))

/-- The ordinary continuous weights come from the analytic outside
factors on finite spherical fibres. -/
def ordinary : ContinuousInduction P N where
  weight := fun h ρ => D.weight h ρ
  continuous := by
    intro M h ρ
    rcases h.eq_or_lt with he | hl
    · subst M
      have he : D.weight h ρ = fun _ => C.discrete N ρ := funext (D.weight_self ρ)
      rw [he]
      exact continuous_const
    · have : Finite (C.Fibre ρ) := (models M hl ρ).finite (profiles M hl)
      exact continuous_weight D h ρ

theorem ordinary_regular (h : M ≤ N)
    (hr : ∀ ρ, ∀ᵐ ξ ∂P.axis h, D.Regular h ρ ξ (P.branch h ρ ξ)) :
    (ordinary D models profiles).Regular h := by
  intro ρ
  filter_upwards [hr ρ] with ξ hx
  obtain ⟨e, he⟩ := hx
  exact ⟨e, fun w => (he w).some.weight_eq⟩

theorem ordinary_coefficient :
    (ordinary D models profiles).coefficient = spectralCoefficient D N := rfl

theorem ordinary_proper (π : L.Rep N) [Finite (P.Occurrence N π)] :
    (ordinary D models profiles).proper π =
      spectralCoefficient D N π - InducingSum.diagonal C N π := by
  have : Finite (InducingSum.proper D N π).Occ :=
    inferInstanceAs (Finite ↥((InducingSum.diagonalSet P N π)ᶜ : Set _))
  let _ := Fintype.ofFinite (InducingSum.proper D N π).Occ
  have hs := (hasSum_fintype (InducingSum.proper D N π).row).summable.hasSum
  rw [InducingSum.proper_row] at hs
  have he := (InducingSum.diagonal_hasSum D N π).add_compl hs
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he.tsum_eq.symm))

include models profiles in
theorem recover_proper (hf : ∀ π ∈ P.disc N, Finite (P.Occurrence N π))
    (ha : ∀ {M : S.Levi} (h : M < N), A.Regular h.le)
    (hr : ∀ (M : S.Levi) (h : M < N) (ρ : P.disc M),
      ∀ᵐ ξ ∂P.axis h.le, D.Regular h.le ρ ξ (P.branch h.le ρ ξ))
    (hn : ∀ {M : S.Levi} (h : M < N), Nontrivial (L.RelativeTwists h.le))
    (he : A.proper =ᵐ[properMeasure P N]
      (fun π => spectralCoefficient D N π - InducingSum.diagonal C N π)) :
    ∀ π, A.proper π = spectralCoefficient D N π - InducingSum.diagonal C N π := by
  have e : (ordinary D models profiles).proper =
      fun π => spectralCoefficient D N π - InducingSum.diagonal C N π := by
    funext π
    by_cases h : π ∈ P.disc N
    · have := hf π h
      exact ordinary_proper D models profiles π
    · rw [off_diagonal _ π h, ordinary_coefficient, InducingSum.diagonal, dite_eq_right h, sub_zero]
  rw [← e] at he
  exact congrFun ((A.proper_ext (ordinary D models profiles)
    (fun h => ⟨ha h, ordinary_regular D models profiles h.le (hr _ h)⟩)
    (fun h => null_axis D h.le (hn h)) he).trans e)

include models profiles reg in
theorem recover_ordinary (ha : ∀ {M : S.Levi} (h : M ≤ N), A.Regular h)
    (he : A.coefficient =ᵐ[P.spectralMeasure N] spectralCoefficient D N) :
    A.coefficient = spectralCoefficient D N :=
  A.coefficient_eq (ordinary D models profiles)
    (fun h => ⟨ha h, ordinary_regular D models profiles h (reg _ h)⟩) he

end ContinuousInduction
end Langlands.Stabilization.Ordinary.Spectral
