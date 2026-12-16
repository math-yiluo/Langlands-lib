import Langlands.Covering.KazhdanPatterson.KPRemoveRegularPlace
import Langlands.Covering.KazhdanPatterson.KPIwahoriAuxiliary
import Langlands.Covering.KazhdanPatterson.KPIntegralComparisonReduction
import Langlands.ClassFieldTheory.Global.Artin.AdicComparison
import Langlands.Global.AdeleQuotientCompactProof

/-! # Reduction to regular identities for a realized cuspidal source -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open NumberField IsDedekindDomain Global Automorphic TraceFormula JacquetLanglands GeneralLinear
open GlobalClassFieldTheory.Reciprocity ClassFieldTheory.Global.Artin BaseChange Unramified
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup
open private KPTracePlace.integral_factor from Langlands.Covering.KazhdanPatterson.KPRemoveAuxiliary
open private KPTraceCoverData.two_auxiliary KPTraceCoverData.finite_places from
  Langlands.Covering.KazhdanPatterson.KPIntegralComparisonReduction

namespace KPTracePlace
variable {r n : ℕ} [NeZero n] {c : ℤ} {V I : Type} [Fintype V]
  (P : V → KPTracePlace r n c) (Q : Bool → KPTracePlace r n c)
  (s : ∀ v, (P v).TwistedModel) (t : ∀ j, (Q j).TwistedModel) (y : ∀ j, (Q j).Test)

/-- Products away from the regular place including the two fixed supercusp tests. -/
def auxiliaryWeight (M : I → ℕ) (d : I → ∀ j, (Q j).Term) (a : I → ∀ v, (P v).Term)
    (x : ∀ v, (P v).Test) : Option I → ℂ
  | none => (∏ j, (Q j).twistedLinear (t j) (y j)) * ∏ v, (P v).twistedLinear (s v) (x v)
  | some i => (M i : ℂ) * (∏ j, (Q j).cover (d i j) (y j)) * ∏ v, (P v).cover (a i v) (x v)

/-- Regular weight comparisons retaining both auxiliary places. -/
def RegularAuxiliaryComparison : Prop :=
  ∃ (I : Type) (M : I → ℕ) (d : I → ∀ j, (Q j).Term) (a : I → ∀ v, (P v).Term)
    (l : Option I → ℕ) (m : Option I → Multiset (Fin (r+1) → ℂˣ))
    (b : Option I → Fin (r+1) → ℂˣ) (spherical : Option I → Prop) (z : ℂˣ),
    (∀ i, l i ≠ 0) ∧ spherical none ∧ HasWeylJacquetSupport b spherical m ∧
    ∀ x : ∀ v, (P v).Test, (∀ v, (P v).Matches (x v)) →
      HasKPRegularWeightComparison l m (auxiliaryWeight P Q s t y M d a x) ∧
      ∀ i, auxiliaryWeight P Q s t y M d a x i ≠ 0 → m i ≠ 0 → ∏ j, (b i ^ l i) j = z

theorem RegularAuxiliaryComparison.cancel (hy : ∀ j, (Q j).IntegralPair (y j))
    (ht : ∀ j, (Q j).twistedLinear (t j) (y j) = (Q j).linear (y j))
    (h : RegularAuxiliaryComparison P Q s t y) : RegularComparison P s := by
  obtain ⟨I,M,d,a,l,m,b,sp,z,hl,hsp,hs,h⟩ := h
  obtain ⟨hc,k,hk⟩ := KPTracePlace.integral_factor Q y hy M d
  let A := ∏ j, (Q j).linear (y j)
  refine ⟨I,k,a,l,m,b,sp,z,hl,hsp,hs,fun x hx => ?_⟩
  have he : auxiliaryWeight P Q s t y M d a x = fun i => A * regularCoefficient P s k a x i := by
    funext i
    cases i <;> simp only [auxiliaryWeight, regularCoefficient, ht, hk, A, mul_assoc]
  have hh := h x hx
  rw [he] at hh
  refine ⟨?_,fun i hi => hh.2 i (mul_ne_zero hc hi)⟩
  intro w hw
  simpa only [mul_assoc, inv_mul_cancel_left₀ (show A ≠ 0 from hc)] using (hh.1 w hw).mul_left A⁻¹

end KPTracePlace

namespace KPTraceCoverData
open scoped KPTracePlace
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
local notation "Place" => HeightOneSpectrum (𝓞 K)

/-- Both comparisons allow a distinguished place `w`. When omitted, `w`
can be a place where the degree is not a unit. -/
def RealizedRegular [CompactSpace (AdeleQuotient K)] (w : Place) : Prop :=
  ∀ {V : Type} [Fintype V] (v : V → Place), Function.Injective v → (∃ i, v i ≠ w) →
    (∀ p : Place, p ≠ w → HeightOneSpectrum.adicAbv K p (n : K) ≠ 1 → p ∈ Set.range v) →
    ∀ a : ∀ i, C.Component (v i),
      (∀ i, v i ≠ w → IsSupercuspidal (a i).π.representation ∧ (a i).ω = 1) →
    ∀ u : Bool → Place, Function.Injective u → (∀ j, u j ∉ insert w (Set.range v)) →
      (∀ j, HeightOneSpectrum.adicAbv K (u j) (n : K) = 1) →
    ∀ q : ∀ j, C.Component (u j),
      (∀ j, IsSupercuspidal (q j).π.representation ∧ (q j).ω = 1) →
    ∀ y : ∀ j, (C.tracePlace (q j)).Test, (∀ j, (C.tracePlace (q j)).IwahoriPair (y j)) →
    ∀ R : CuspidalOperatorRealization K r, HasUnitaryCentralCharacter R →
      CuspidalPairPoles.IsTrivialOnSplitCentre R →
      (∀ p ∉ Set.range (Sum.elim v u), ∃ φ : R.realization.Space, φ ≠ 0 ∧
        ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) p, R.realization.localRepresentation p k φ = φ) →
    ∀ (s : ∀ i, (C.tracePlace (a i)).TwistedModel) (t : ∀ j, (C.tracePlace (q j)).TwistedModel),
      (∀ i, C.RealizedTwist R (adicComparison (v i)).symm (a i) (s i)) →
      (∀ j, C.RealizedTwist R (adicComparison (u j)).symm (q j) (t j)) →
      KPTracePlace.RegularAuxiliaryComparison (fun i => C.tracePlace (a i))
        (fun j => C.tracePlace (q j)) s t y

variable [CompactSpace (AdeleQuotient K)]

set_option maxHeartbeats 2500000 in
private theorem comparison_of_realized (hr : 0 < r) {w : Place} (h : C.RealizedRegular w)
    {V : Type} [Fintype V] (v : V → Place) (hv : Function.Injective v) (hne : ∃ i, v i ≠ w)
    (hV : ∀ p : Place, p ≠ w → HeightOneSpectrum.adicAbv K p (n : K) ≠ 1 → p ∈ Set.range v)
    (a : ∀ i, C.Component (v i))
    (ha : ∀ i, v i ≠ w → IsSupercuspidal (a i).π.representation ∧ (a i).ω = 1) :
    ∃ (S : Type) (d : S → ∀ i, (C.tracePlace (a i)).Term),
      KPTracePlace.Comparison (fun i => C.tracePlace (a i)) d := by
  obtain ⟨u,hu,hu'⟩ := KPTraceCoverData.two_auxiliary C hr _ ((Set.finite_range v).insert w)
  choose q hq hω hy using fun j => iwahoriAuxiliary C hr (u j) (hu' j).2.1
  choose y hy using hy
  let p := Sum.elim v u
  have hp : Function.Injective p := Sum.elim_injective.mpr ⟨hv,hu,fun i j he =>
    (hu' j).1 (.inr ⟨i,he⟩)⟩
  let A : ∀ i, C.Component (p i)
    | .inl i => a i
    | .inr j => q j
  obtain ⟨R,S,hR,hZ,hout,hs⟩ := kpGlobalizeComponents K r n c C (fun z => (adicComparison z).symm)
    (fun z => ⟨continuous_adicComparison_symm z,continuous_adicComparison z⟩) p hp A ⟨.inr false,hq false⟩
  let s := fun i => S (.inl i)
  let t := fun j => S (.inr j)
  have H := h v hv hne hV a ha u hu (fun j => (hu' j).1) (fun j => (hu' j).2.1)
    q (fun j => ⟨hq j,hω j⟩) y hy R hR hZ hout s t (fun i => hs (.inl i)) (fun j => hs (.inr j))
  exact KPTracePlace.removeRegularPlace _ s (KPTracePlace.RegularAuxiliaryComparison.cancel _ _ s t y
    (fun j => (hy j).1) (fun j => C.twistedLinear_iwahoriPair
      (v := u j) (e := (adicComparison (u j)).symm) (a := q j) (continuous_adicComparison (u j))
      (hs (.inr j)) (hy j)) H)

set_option maxHeartbeats 1800000 in
theorem paired_of_realized (hm : 0 < r) {w : Place} (h : C.RealizedRegular w)
    (t : C.Component w) : C.Paired t := by
  classical
  obtain ⟨T,hT,⟨z,hz⟩,hw,hcover⟩ := KPTraceCoverData.finite_places w n
  let := hT.fintype
  let v : T → Place := Subtype.val
  have hne (i : T) : v i ≠ w := fun he => hw (he ▸ i.property : w ∈ T)
  choose a ha using fun i : T => C.exists_trivial_component (v i) hm
  obtain ⟨S,b,hb⟩ := C.comparison_of_realized hm h v Subtype.val_injective ⟨⟨z,hz⟩,hne _⟩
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
  have hfull := C.comparison_of_realized hm h u hu ⟨some ⟨z,hz⟩,hne _⟩
    (fun p h₁ h₂ => ⟨some ⟨p,hcover p h₁ h₂⟩,rfl⟩) q hq
  have hB : (fun i => C.tracePlace (q i)) =
      fun i : Option T => i.elim (C.tracePlace t) (fun j => C.tracePlace (a j)) := by
    funext i
    cases i <;> rfl
  obtain ⟨ι,d,hd⟩ := Eq.mp (congrArg (fun P : Option T → KPTracePlace r n c =>
    ∃ (S : Type) (d : S → ∀ i, (P i).Term), KPTracePlace.Comparison P d) hB) hfull
  exact ⟨T,inferInstance,v,a,S,ι,b,d,hb,hd⟩

set_option maxHeartbeats 1200000 in
theorem realizes_of_realized (hm : 0 < r) {w : Place} (h : C.RealizedRegular w) : C.Realizes w := by
  intro D ω hω _ W _ _ π hi hs hact
  let t : C.Component w := ⟨D, SmoothRep.of π hs.isAdmissible.1, hs, hi, ω, hact,
    fun z => hω z.val z.property⟩
  refine ⟨1,t,rfl,?_,fun _ _ => rfl,?_,C.paired_of_realized hm h t⟩
  · simp
  · change Nonempty ((twist 1 π).Equiv π)
    rw [twist_one]
    exact ⟨Representation.Equiv.refl _⟩

end KPTraceCoverData

/-- Regular comparisons for globalized components at finite places. -/
def KPRealizedRegularStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (w : HeightOneSpectrum (𝓞 K)),
    1 < n → ∀ r : ℕ, 0 < r → ∀ (c : ℤ) (C : KPTraceCoverData hζ (r+1) c), C.RealizedRegular w

def KPRealizedRegularReductionStatement : Prop :=
  KPRealizedRegularStatement → KPSquareIntegrableLiftExistenceStatement

theorem kpRealizedRegularReduction : KPRealizedRegularReductionStatement := by
  intro h
  apply kpAdelicComparisonReduction
  intro K _ _ _ n _ hζ w hn r hr c C
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have hr' : 0 < r := Nat.lt_of_succ_lt_succ hr
  exact C.realizes_of_realized hr' (h K n hζ w hn r hr' c C)

end Langlands.KazhdanPatterson
