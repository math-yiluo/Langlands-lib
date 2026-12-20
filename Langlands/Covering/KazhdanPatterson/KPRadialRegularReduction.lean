import Langlands.Covering.KazhdanPatterson.KPRadialScaledComponents
import Langlands.Covering.KazhdanPatterson.KPTraceRegularModel
import Langlands.Covering.KazhdanPatterson.KPRemovePositivePlace

/-! # Reduction of the lift to regular comparisons for radial kernels -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
namespace Langlands.KazhdanPatterson
open NumberField IsDedekindDomain Global Automorphic TraceFormula JacquetLanglands GeneralLinear
open GlobalClassFieldTheory.Reciprocity ClassFieldTheory.Global.Artin BaseChange Unramified
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup
open private KPTraceCoverData.two_auxiliary KPTraceCoverData.finite_places from
  Langlands.Covering.KazhdanPatterson.KPIntegralComparisonReduction
namespace KPTraceCoverData
open scoped KPTracePlace
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
local notation "Place" => HeightOneSpectrum (𝓞 K)
open KPArchRadial Langlands.Analysis.OperatorIdeals
variable [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]

/-- Normalized comparisons on a family of free places containing every place dividing
`n`, two fixed Iwahori tests, and one further regular test. -/
def RadialRegular (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure] : Prop :=
  ∀ {V : Type} [Fintype V] (v : V → Place), Function.Injective v →
    (∀ p : Place, p ∉ Set.range v → HeightOneSpectrum.adicAbv K p (n : K) = 1) →
    ∀ a : ∀ i, C.Component (v i),
    ∀ u : Bool → Place, Function.Injective u → (∀ j, u j ∉ Set.range v) →
    ∀ q : ∀ j, C.Component (u j),
      (∀ j, IsSupercuspidal (q j).π.representation ∧ (q j).ω = 1) →
    ∀ y : ∀ j, (C.tracePlace (q j)).Test, (∀ j, (C.tracePlace (q j)).IwahoriPair (y j)) →
    ∀ (S : KPLinearIndex K r) (d : NumberField.InfinitePlace K → ℝ)
      (g : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1)),
      (∀ j x, (g j).val.val x = archLinearPower μC n d j x) →
      operatorTrace (kpLinearInfiniteOperator S (g 0)) ≠ 0 → HasUnitaryCentralCharacter S.val →
      IsCuspidalRealizationSphericalAtInfinity S.val →
      (∀ p ∉ Set.range (Sum.elim v u), ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
        ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) p, S.val.realization.localRepresentation p k φ = φ) →
    ∀ (s : ∀ i, (C.tracePlace (a i)).TwistedModel) (t : ∀ j, (C.tracePlace (q j)).TwistedModel),
      (∀ i, C.RealizedTwist S.val (adicComparison (v i)).symm (a i) (s i)) →
      (∀ j, C.RealizedTwist S.val (adicComparison (u j)).symm (q j) (t j)) →
    ∀ k ∉ Set.range (Sum.elim v u), ∀ b : C.Component k,
      KPTracePlace.RegularTestComparison (fun i => C.tracePlace (a i))
        (fun j => C.tracePlace (q j)) s t y (C.tracePlace b) (C.modelWeight S b)

variable {μC : Measure (GeneralLinear (r+1) ℂ)} [μC.IsHaarMeasure]

private theorem comparison_of_radial (hr : 0 < r) (h : C.RadialRegular μC)
    {V : Type} [Fintype V] (v : V → Place) (hv : Function.Injective v) (w : Place) (hw : w ∉ Set.range v)
    (hV : ∀ p : Place, p ∉ insert w (Set.range v) → HeightOneSpectrum.adicAbv K p (n : K) = 1)
    (a : ∀ i, C.Component (v i)) :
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
  have hwp : w ∉ Set.range p := by
    rintro ⟨i | j,he⟩
    · exact hw ⟨i,he⟩
    · exact (hu' j).1 (.inl he)
  obtain ⟨R,d,g,S,b,t,hg,htr,hR,hinf,hout,hs,hb,_,hbpos⟩ :=
    kpRadialScaledComponents K r n μC c C (fun z => (adicComparison z).symm)
      (fun z => ⟨continuous_adicComparison_symm z,continuous_adicComparison z⟩) p hp A ⟨.inr false,hq false⟩ w hwp
  let z : Option V → Place := fun i => i.elim w v
  let B : ∀ i, C.Component (z i)
    | none => b
    | some i => a i
  let s : ∀ i, (C.tracePlace (B i)).TwistedModel
    | none => t
    | some i => S (.inl i)
  let l := fun j => S (.inr j)
  have hz : Function.Injective z := by
    rintro (_ | i) (_ | j) he
    · rfl
    · exact (hw ⟨j,he.symm⟩).elim
    · exact (hw ⟨i,he⟩).elim
    · exact congrArg some (hv he)
  have hzr : Set.range z = insert w (Set.range v) := by
    ext x
    constructor
    · rintro ⟨_ | i,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨i,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩
  have hsub : insert w (Set.range p) ⊆ Set.range (Sum.elim z u) := by
    rintro x (rfl | ⟨i | j,rfl⟩)
    · exact ⟨.inl none,rfl⟩
    · exact ⟨.inl (some i),rfl⟩
    · exact ⟨.inr j,rfl⟩
  have hs' : ∀ i, C.RealizedTwist R.val (adicComparison (z i)).symm (B i) (s i) := by
    rintro (_ | i)
    · exact hb
    · exact hs (.inl i)
  obtain ⟨k,hk,hkn⟩ := C.exists_integralAuxiliary hr (Set.finite_range (Sum.elim z u))
  obtain ⟨b',hproj⟩ := C.regularModel k hr hkn.1
  have H := h z hz (by rw [hzr]; exact hV) B u hu (by rw [hzr]; exact fun j => (hu' j).1)
    q (fun j => ⟨hq j,hω j⟩) y hy R d g hg htr hR hinf (fun x hx => hout x (mt (@hsub x) hx)) s l
    hs' (fun j => hs (.inr j)) k hk b'
  have haux := KPTracePlace.removeSection _ _ s l y _ _ (fun j => (hy j).1)
    (hproj R (hout k (mt (@hsub k) hk))) H
  have hreg := KPTracePlace.RegularAuxiliaryComparison.cancel _ _ s l y (fun j => (hy j).1)
    (fun j => C.twistedLinear_iwahoriPair (v := u j) (e := (adicComparison (u j)).symm)
      (a := q j) (continuous_adicComparison (u j)) (hs (.inr j)) (hy j)) haux
  obtain ⟨I,f,hf⟩ := KPTracePlace.removeRegularPlace _ s hreg
  obtain ⟨i,hi⟩ := KPTracePlace.removePositivePlace (fun i => C.tracePlace (B i)) f hbpos hf
  exact ⟨Unit,_,hi⟩

theorem paired_of_radial (hm : 0 < r) {w : Place} (h : C.RadialRegular μC)
    (t : C.Component w) : C.Paired t := by
  classical
  obtain ⟨T,hT,_,hw,hcover⟩ := KPTraceCoverData.finite_places w n
  let := hT.fintype
  let v : T → Place := Subtype.val
  have hne (i : T) : v i ≠ w := fun he => hw (he ▸ i.property : w ∈ T)
  choose a _ha using fun i : T => C.exists_trivial_component (v i) hm
  obtain ⟨S,b,hb⟩ := C.comparison_of_radial hm h v Subtype.val_injective w
    (by rintro ⟨i,he⟩; exact hne i he) (by
      intro p hp
      by_contra hbad
      exact hp (.inr ⟨⟨p,hcover p (fun he => hp (.inl he)) hbad⟩,rfl⟩)) a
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
  obtain ⟨w',hw',_⟩ := C.exists_integralAuxiliary hm (Set.finite_range u)
  have hfull := C.comparison_of_radial hm h u hu w' hw' (by
    intro p hp
    by_contra hbad
    have hpw : p ≠ w := fun he => hp (.inr ⟨none,he.symm⟩)
    exact hp (.inr ⟨some ⟨p,hcover p hpw hbad⟩,rfl⟩)) q
  have hB : (fun i => C.tracePlace (q i)) =
      fun i : Option T => i.elim (C.tracePlace t) (fun j => C.tracePlace (a j)) := by
    funext i
    cases i <;> rfl
  obtain ⟨ι,d,hd⟩ := Eq.mp (congrArg (fun P : Option T → KPTracePlace r n c =>
    ∃ (S : Type) (d : S → ∀ i, (P i).Term), KPTracePlace.Comparison P d) hB) hfull
  exact ⟨T,inferInstance,v,a,S,ι,b,d,hb,hd⟩

set_option maxHeartbeats 1200000 in
theorem realizes_of_radial (hm : 0 < r) {w : Place} (h : C.RadialRegular μC) : C.Realizes w := by
  intro D ω hω _ W _ _ π hi hs hact
  let t : C.Component w := ⟨D, SmoothRep.of π hs.isAdmissible.1, hs, hi, ω, hact,
    fun z => hω z.val z.property⟩
  refine ⟨1,t,rfl,?_,fun _ _ => rfl,?_,C.paired_of_radial hm h t⟩
  · simp
  · change Nonempty ((twist 1 π).Equiv π)
    rw [twist_one]
    exact ⟨Representation.Equiv.refl _⟩

end KPTraceCoverData

/-- The normalized comparison needed over totally complex fields. -/
def KPRadialRegularStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty),
    1 < n → ∀ r : ℕ, 0 < r → ∀ (c : ℤ) (C : KPTraceCoverData hζ (r+1) c)
      [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
      (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure], C.RadialRegular μC

def KPRadialRegularReductionStatement : Prop :=
  KPRadialRegularStatement → KPSquareIntegrableLiftExistenceStatement

theorem kpRadialRegularReduction : KPRadialRegularReductionStatement := by
  intro h
  apply kpAdelicComparisonReduction
  intro K _ _ _ n _ hζ w hn r hr c C
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have hr' : 0 < r := Nat.lt_of_succ_lt_succ hr
  let : MeasurableSpace (GeneralLinear (r+1) ℂ) := borel _
  have : BorelSpace (GeneralLinear (r+1) ℂ) := ⟨rfl⟩
  exact C.realizes_of_radial hr' (h K n hζ hn r hr' c C Measure.haar)

#check KPTraceCoverData.RadialRegular
#check KPRadialRegularStatement
#check KPRadialRegularReductionStatement
end Langlands.KazhdanPatterson
