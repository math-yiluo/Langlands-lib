import Langlands.Covering.KazhdanPatterson.KPIntegralAuxiliary
import Langlands.Covering.KazhdanPatterson.KPWildAuxiliary
import Langlands.Covering.KazhdanPatterson.KPRemoveAuxiliary
import Langlands.Representation.Twist.AlgebraProof

/-! # Reduction to normalized comparisons with two fixed integral tests -/

noncomputable section
namespace Langlands.KazhdanPatterson
open IsDedekindDomain NumberField JacquetLanglands GeneralLinear Filter
open GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

namespace KPTracePlace
variable {n m : ℕ} [NeZero n] {c : ℤ} {V : Type} [Fintype V]

/-- Spectral multiplicities and models may be chosen separately for each comparison. -/
def HasAuxiliaryComparison (P : V → KPTracePlace m n c) (Q : Bool → KPTracePlace m n c)
    (y : ∀ j, (Q j).Test) : Prop :=
  ∃ (ι : Type) (s : ∀ i, (P i).TwistedModel) (M : ι → ℕ) (b : ι → ∀ j, (Q j).Term)
    (a : ι → ∀ i, (P i).Term), AuxiliaryComparison P Q y s M b a

end KPTracePlace

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (m+1) c)
local notation "Place" => HeightOneSpectrum (𝓞 K)

/-- Only the distinguished place may have a non-supercuspidal prescription, or
be omitted even though the degree is a nonunit there. -/
def IntegralComparisons (w : Place) : Prop :=
  ∀ {V : Type} [Fintype V] (v : V → Place), Function.Injective v → (∃ i, v i ≠ w) →
    (∀ p : Place, p ≠ w → HeightOneSpectrum.adicAbv K p (n : K) ≠ 1 → p ∈ Set.range v) →
    ∀ a : ∀ i, C.Component (v i),
      (∀ i, v i ≠ w → IsSupercuspidal (a i).π.representation ∧ (a i).ω = 1) →
    ∀ u : Bool → Place, Function.Injective u → (∀ j, u j ∉ insert w (Set.range v)) →
      (∀ j, HeightOneSpectrum.adicAbv K (u j) (n : K) = 1) →
    ∀ q : ∀ j, C.Component (u j),
      (∀ j, IsSupercuspidal (q j).π.representation ∧ (q j).ω = 1) →
    ∀ y : ∀ j, (C.tracePlace (q j)).Test, (∀ j, (C.tracePlace (q j)).IntegralPair (y j)) →
      KPTracePlace.HasAuxiliaryComparison (fun i => C.tracePlace (a i)) (fun j => C.tracePlace (q j)) y

private theorem two_auxiliary (hm : 0 < m) (T : Set Place) (hT : T.Finite) :
    ∃ u : Bool → Place, Function.Injective u ∧ ∀ j, u j ∉ T ∧ C.IntegralAuxiliary (u j) := by
  obtain ⟨v,hv,z,hz,hne,ha,hb⟩ := C.integralAuxiliary hm T hT
  refine ⟨fun j => if j then v else z, ?_, ?_⟩
  · intro i j hij
    cases i <;> cases j <;> simp_all only [Bool.false_eq_true, ↓reduceIte, Ne.symm hne]
  · rintro (_ | _)
    · exact ⟨hz,hb⟩
    · exact ⟨hv,ha⟩

set_option maxHeartbeats 1200000 in
private theorem comparison (hm : 0 < m) {w : Place} (h : C.IntegralComparisons w)
    {V : Type} [Fintype V] (v : V → Place) (hv : Function.Injective v) (hne : ∃ i, v i ≠ w)
    (hV : ∀ p : Place, p ≠ w → HeightOneSpectrum.adicAbv K p (n : K) ≠ 1 → p ∈ Set.range v)
    (a : ∀ i, C.Component (v i))
    (ha : ∀ i, v i ≠ w → IsSupercuspidal (a i).π.representation ∧ (a i).ω = 1) :
    ∃ (S : Type) (d : S → ∀ i, (C.tracePlace (a i)).Term),
      KPTracePlace.Comparison (fun i => C.tracePlace (a i)) d := by
  obtain ⟨u,hu,hq⟩ := C.two_auxiliary hm _ ((Set.finite_range v).insert w)
  choose q hsc hω hy using fun j => (hq j).2.2
  choose y hy using hy
  obtain ⟨ι,s,M,b,d,he⟩ := h v hv hne hV a ha u hu (fun j => (hq j).1)
    (fun j => (hq j).2.1) q (fun j => ⟨hsc j,hω j⟩) y hy
  exact KPTracePlace.removeAuxiliary (fun i => C.tracePlace (a i)) (fun j => C.tracePlace (q j))
    y hy s M b d he

private theorem finite_places (w : Place) (n : ℕ) [NeZero n] :
    ∃ T : Set Place, T.Finite ∧ T.Nonempty ∧ w ∉ T ∧
      ∀ p : Place, p ≠ w → HeightOneSpectrum.adicAbv K p (n : K) ≠ 1 → p ∈ T := by
  have h : {p : Place | HeightOneSpectrum.adicAbv K p (n : K) ≠ 1}.Finite :=
    eventually_cofinite.mp (KTheory.eventually_adicAbv_eq_one
      (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : K) ≠ 0))
  have : Infinite (HeightOneSpectrum (𝓞 K)) := Global.numberField_finitePlaces_infinite K
  obtain ⟨p,hp⟩ := exists_ne w
  refine ⟨insert p ({v : Place | HeightOneSpectrum.adicAbv K v (n : K) ≠ 1} \ {w}),
    h.sdiff.insert _, ⟨p, .inl rfl⟩, ?_, fun _ hv hn => .inr ⟨hn,hv⟩⟩
  rintro (he | hw)
  · exact hp he.symm
  · exact hw.2 rfl

set_option maxHeartbeats 1200000 in
theorem paired_of_integral (hm : 0 < m) {w : Place} (h : C.IntegralComparisons w)
    (t : C.Component w) : C.Paired t := by
  classical
  obtain ⟨T,hT,⟨z,hz⟩,hw,hcover⟩ := finite_places w n
  let := hT.fintype
  let v : T → Place := Subtype.val
  have hne (i : T) : v i ≠ w := fun he => hw (he ▸ i.property : w ∈ T)
  choose a ha using fun i : T => C.exists_trivial_component (v i) hm
  obtain ⟨S,b,hb⟩ := C.comparison hm h v Subtype.val_injective ⟨⟨z,hz⟩,hne _⟩
    (fun p h₁ h₂ => ⟨⟨p,hcover p h₁ h₂⟩,rfl⟩) a (fun i _ => ha i)
  let u : Option T → Place := fun i => i.elim w v
  let q : ∀ i, C.Component (u i) := fun i => match i with
    | none => t
    | some j => a j
  have hu : Function.Injective u := by
    rintro (_ | i) (_ | j) he
    · rfl
    · exact (hne j he.symm).elim
    · exact (hne i he).elim
    · exact congrArg some (Subtype.ext he)
  have hq : ∀ i, u i ≠ w → IsSupercuspidal (q i).π.representation ∧ (q i).ω = 1 := by
    rintro (_ | i) h'
    · exact (h' rfl).elim
    · exact ha i
  have hfull := C.comparison hm h u hu ⟨some ⟨z,hz⟩,hne _⟩
    (fun p h₁ h₂ => ⟨some ⟨p,hcover p h₁ h₂⟩,rfl⟩) q hq
  have hB : (fun i => C.tracePlace (q i)) =
      fun i : Option T => i.elim (C.tracePlace t) (fun j => C.tracePlace (a j)) := by
    funext i
    cases i <;> rfl
  obtain ⟨ι,d,hd⟩ := Eq.mp (congrArg (fun P : Option T → KPTracePlace m n c =>
    ∃ (S : Type) (d : S → ∀ i, (P i).Term), KPTracePlace.Comparison P d) hB) hfull
  exact ⟨T,inferInstance,v,a,S,ι,b,d,hb,hd⟩

set_option maxHeartbeats 1200000 in
theorem realizes_of_integral (hm : 0 < m) {w : Place} (h : C.IntegralComparisons w) : C.Realizes w := by
  intro D ω hω _ W _ _ π hi hs hact
  let t : C.Component w := ⟨D, SmoothRep.of π hs.isAdmissible.1, hs, hi, ω, hact,
    fun z => hω z.val z.property⟩
  refine ⟨1,t,rfl,?_,fun _ _ => rfl,?_,C.paired_of_integral hm h t⟩
  · simp
  · change Nonempty ((twist 1 π).Equiv π)
    rw [twist_one]
    exact ⟨Representation.Equiv.refl _⟩

end KPTraceCoverData

/-- A normalized comparison for a finite set of varying places and two fixed tests. -/
def KPIntegralComparisonsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (w : HeightOneSpectrum (𝓞 K)),
    1 < n → ∀ m : ℕ, 0 < m → ∀ (c : ℤ) (C : KPTraceCoverData hζ (m+1) c), C.IntegralComparisons w

def KPIntegralComparisonReductionStatement : Prop :=
  KPIntegralComparisonsStatement → KPSquareIntegrableLiftExistenceStatement

theorem kpIntegralComparisonReduction : KPIntegralComparisonReductionStatement := by
  intro h
  apply kpAdelicComparisonReduction
  intro K _ _ _ n _ hζ w hn m hm c C
  have hm' : 0 < m := Nat.lt_of_succ_lt_succ hm
  exact C.realizes_of_integral hm' (h K n hζ w hn m hm' c C)

#check KPIntegralComparisonsStatement
#check KPIntegralComparisonReductionStatement
end Langlands.KazhdanPatterson
