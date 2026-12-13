import Langlands.BaseChange.Unitary.SimilitudeElementaryTraceProof
import Langlands.BaseChange.Unitary.SimilitudeTwistedElementaryTraceProof
import Langlands.BaseChange.Unitary.SimilitudeIwahoriContraction

/-!
# Detection of unramified principal series by elementary traces

Labesse's detection of unramified principal series by elementary traces for the similitude
groups of an unramified unitary datum, reduced to the theorem of Borel and Casselman for
the representation at hand: an irreducible admissible representation with a nonzero vector
fixed by the standard Iwahori subgroup is a subquotient of an unramified principal series.
A nonzero elementary trace makes the fixed vectors of the Jacquet module under the Levi
level nonzero (by the elementary trace formula). When the Levi level contains a Levi
conjugate of the standard Iwahori subgroup of the Levi, Jacquet's lemma gives a nonzero
vector fixed by the standard Iwahori subgroup.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Jacquet
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

/-- A linear endomorphism with nonzero trace lives on a nonzero submodule. -/
theorem ne_bot_of_trace_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {X : Submodule ℂ V}
    {f : Module.End ℂ X} (hf : LinearMap.trace ℂ X f ≠ 0) : X ≠ ⊥ := by
  intro hX
  have : Subsingleton X := Submodule.subsingleton_iff_eq_bot.mpr hX
  exact hf (by rw [Subsingleton.elim f 0, map_zero])

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- **Detection by the ordinary elementary trace**, given the theorem of Borel and Casselman
for the representation `ρ` of the base similitude group. -/
theorem unramifiedSimilitudeElementaryTraceDetection_of_iwahoriPrincipalSeries {F : Type*}
    [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {n : ℕ} [NeZero n]
    {D : UnramifiedSimilitudeDatum F n} (p : SimilitudeElementaryParameter D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (KF JF : CompactOpenLevel D.base.G)
    (ρ : Representation ℂ D.base.G V) (hρ : IsAdmissible ρ)
    (hBC : ρ.IsIrreducible → fixedVectors ρ D.base.iwahori ≠ ⊥ →
      D.base.IsUnramifiedPrincipalSeriesSubquotient ρ) :
    UnramifiedSimilitudeElementaryTraceDetection p KF JF ρ hρ := by
  intro hirr hlev hK hopen hne
  obtain ⟨_, _, htr⟩ := unramifiedSimilitudeElementaryTrace p KF JF ρ hρ hlev hopen
  rw [htr] at hne
  exact hBC hirr (p.base.fixedVectors_iwahori_ne_bot p.valuation_base_scalar_lt_one
    ρ hρ _ hK (ne_bot_of_trace_ne_zero (right_ne_zero_of_mul hne)))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- **Detection by the twisted elementary trace**, given the theorem of Borel and Casselman
for the representation `ρ` of the upper similitude group. -/
theorem unramifiedSimilitudeTwistedElementaryTraceDetection_of_iwahoriPrincipalSeries
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    {D : UnramifiedSimilitudeDatum F n} (p : SimilitudeElementaryParameter D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (KL JL : CompactOpenLevel D.upper.G)
    (ρ : Representation ℂ D.upper.G V) (hρ : IsAdmissible ρ)
    (A : ρ.Equiv (ρ.comp D.action.toMonoidHom))
    (hBC : ρ.IsIrreducible → fixedVectors ρ D.upper.iwahori ≠ ⊥ →
      D.upper.IsUnramifiedPrincipalSeriesSubquotient ρ) :
    UnramifiedSimilitudeTwistedElementaryTraceDetection p KL JL ρ hρ A := by
  intro hirr hAl hlev hσJ hσNbar hσN hσM hK hσ hopen hne
  obtain ⟨_, _, htr⟩ := unramifiedSimilitudeTwistedElementaryTrace p KL JL ρ hρ A hAl hlev
    hσNbar hσJ hσ hσN hσM hopen
  rw [htr] at hne
  have hJK : JL.subgroup.comap p.leviL.subtype = KL.subgroup.comap p.leviL.subtype := by
    ext m
    have h := SetLike.ext_iff.mp hlev.levi_eq m.val
    simp only [Subgroup.mem_inf, m.property, and_true] at h
    exact h
  obtain ⟨m, hm⟩ := hK
  exact hBC hirr (p.upper.fixedVectors_iwahori_ne_bot
    p.valuation_upper_scalar_lt_one ρ hρ _ ⟨m, hJK ▸ hm⟩
    (ne_bot_of_trace_ne_zero (right_ne_zero_of_mul hne)))

end Langlands.BaseChange.Unitary
