import Langlands.Covering.KazhdanPatterson.KPRadialRegularReduction
import Langlands.Covering.KazhdanPatterson.KPTraceProductFamily

/-! # Reduction of the lift to products on a finite set of places -/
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
namespace KPTraceCoverData
open scoped KPTracePlace
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
local notation "Place" => HeightOneSpectrum (𝓞 K)
open KPArchRadial Langlands.Analysis.OperatorIdeals
variable [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]

/-- The distinguished index is spherical. At all other indices the actual
ordinary representation is realized by a twist of the given component. -/
def RadialProduct (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure] : Prop :=
  ∀ (V : Finset (Global.FinitePlace K)) (d : ∀ v : V, C.Component v.val)
    (q : Bool → ↥V), Function.Injective q → ∀ k : V, k ∉ Set.range q →
    (∀ p : Place, (p ∉ V ∨ p = k.val) → HeightOneSpectrum.adicAbv K p (n : K) = 1) →
    ∀ y : ∀ v : V, (C.tracePlace (d v)).Test,
    (∀ j, (C.tracePlace (d (q j))).IwahoriPair (y (q j))) →
    ∀ (S : KPLinearIndex K r) (R : NumberField.InfinitePlace K → ℝ)
      (g : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1)),
    (∀ j x, (g j).val.val x = archLinearPower μC n R j x) →
    operatorTrace (kpLinearInfiniteOperator S (g 0)) ≠ 0 → HasUnitaryCentralCharacter S.val →
    IsCuspidalRealizationSphericalAtInfinity S.val →
    (∀ p : Place, (p ∉ V ∨ p = k.val) → ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ z ∈ FiniteAdelicGL.localIntegral K (r+1) p, S.val.realization.localRepresentation p z φ = φ) →
    (∀ v : V, v ≠ k → ∃ t, C.RealizedTwist S.val (kpTraceCompletion v.val) (d v) t) →
    KPTracePlace.ProductComparison (fun v : V => C.tracePlace (d v)) (fun v => C.modelWeight S (d v))
      (Set.range q) y k

variable {μC : Measure (GeneralLinear (r+1) ℂ)} [μC.IsHaarMeasure]

private theorem product_reindex (h : C.RadialProduct μC) {J : Type} [Fintype J]
    (V : Finset (Global.FinitePlace K)) (e : J ≃ ↥V) (d : ∀ i, C.Component (e i).val)
    (q : Bool → J) (hq : Function.Injective q) (k : J) (hk : k ∉ Set.range q)
    (hn : ∀ p : Place, (p ∉ V ∨ p = (e k).val) → HeightOneSpectrum.adicAbv K p (n : K) = 1)
    (y : ∀ i, (C.tracePlace (d i)).Test) (hy : ∀ j, (C.tracePlace (d (q j))).IwahoriPair (y (q j)))
    (S : KPLinearIndex K r) (R : NumberField.InfinitePlace K → ℝ)
    (g : ℕ → ArchimedeanGL.SmoothCompactKernel K (r+1))
    (hg : ∀ j x, (g j).val.val x = archLinearPower μC n R j x)
    (ht : operatorTrace (kpLinearInfiniteOperator S (g 0)) ≠ 0) (hχ : HasUnitaryCentralCharacter S.val)
    (hinf : IsCuspidalRealizationSphericalAtInfinity S.val)
    (ho : ∀ p : Place, (p ∉ V ∨ p = (e k).val) → ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ z ∈ FiniteAdelicGL.localIntegral K (r+1) p, S.val.realization.localRepresentation p z φ = φ)
    (hd : ∀ i, i ≠ k → ∃ t, C.RealizedTwist S.val (kpTraceCompletion (e i).val) (d i) t) :
    KPTracePlace.ProductComparison (fun i => C.tracePlace (d i)) (fun i => C.modelWeight S (d i))
      (Set.range q) y k := by
  obtain ⟨d', rfl⟩ : ∃ d' : ∀ v : V, C.Component v.val, d = fun i => d' (e i) :=
    ⟨Equiv.piCongrLeft _ e d, funext fun i => (Equiv.piCongrLeft_apply_apply (fun v : V => C.Component v.val) e d i).symm⟩
  obtain ⟨y', rfl⟩ : ∃ y' : ∀ v : V, (C.tracePlace (d' v)).Test, y = fun i => y' (e i) :=
    ⟨Equiv.piCongrLeft _ e y, funext fun i => (Equiv.piCongrLeft_apply_apply (fun v : V => (C.tracePlace (d' v)).Test) e y i).symm⟩
  have H := h V d' (e ∘ q) (e.injective.comp hq) (e k)
    (fun ⟨j,hj⟩ => hk ⟨j,e.injective hj⟩) hn y' hy S R g hg ht hχ hinf ho (by
      intro v hv
      obtain ⟨i,rfl⟩ := e.surjective v
      exact hd i (fun he => hv (congrArg e he)))
  have he : (fun i => e i ∈ Set.range (e ∘ q)) = Set.range q := by
    funext i
    exact propext ⟨fun ⟨j,hj⟩ => ⟨j,e.injective hj⟩,fun ⟨j,hj⟩ => ⟨j,congrArg e hj⟩⟩
  have H' := KPTracePlace.ProductComparison.reindex _ _ _ _ e k H
  rw [← he]
  exact H'

theorem regular_of_product (h : C.RadialProduct μC) : C.RadialRegular μC := by
  classical
  intro W _ v hv hn a u hu huv b _ y hy S R g hg ht hχ hinf ho s t hs hb k hk m
  let f : Option (Bool ⊕ W) → Place := fun i => i.elim k (Sum.elim u v)
  have hsub : ∀ i, Sum.elim u v i ∈ Set.range (Sum.elim v u) := by
    rintro (j | i)
    · exact ⟨.inr j,rfl⟩
    · exact ⟨.inl i,rfl⟩
  have hinj : Function.Injective (Sum.elim u v) := Sum.elim_injective.mpr
    ⟨hu,hv,fun j i he => huv j ⟨i,he.symm⟩⟩
  have hf : Function.Injective f := by
    rintro (_ | i) (_ | j) he
    · rfl
    · exact (hk (by change f none ∈ _; rw [he]; exact hsub j)).elim
    · exact (hk (by change f none ∈ _; rw [← he]; exact hsub i)).elim
    · exact congrArg some (hinj he)
  let V := (Set.finite_range f).toFinset
  have mem (i) : f i ∈ V := (Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩
  let e : Option (Bool ⊕ W) ≃ ↥V := Equiv.ofBijective (fun i => ⟨f i,mem i⟩) (by
    constructor
    · exact fun _ _ he => hf (congrArg Subtype.val he)
    · intro j
      obtain ⟨i,hi⟩ := (Set.Finite.mem_toFinset _).mp j.property
      exact ⟨i,Subtype.ext hi⟩)
  have hout (p : Place) (hp : p ∉ V ∨ p = (e none).val) : p ∉ Set.range (Sum.elim v u) := by
    rcases hp with hp|rfl
    · rintro ⟨i|j,rfl⟩
      · exact hp (mem (some (.inr i)))
      · exact hp (mem (some (.inl j)))
    · exact hk
  let d : ∀ i, C.Component (e i).val
    | none => m
    | some (.inl j) => b j
    | some (.inr i) => a i
  let z : ∀ i, (C.tracePlace (d i)).Test
    | none => 0
    | some (.inl j) => y j
    | some (.inr _) => 0
  let q : Bool → Option (Bool ⊕ W) := fun j => some (.inl j)
  have hq : Function.Injective q := fun _ _ he => Sum.inl.inj (Option.some.inj he)
  have h₀ : none ∉ Set.range q := by rintro ⟨j,hj⟩; cases hj
  have H := C.product_reindex h V e d q hq none h₀
    (fun p hp => hn p (fun ⟨i,hi⟩ => hout p hp ⟨.inl i,hi⟩)) z hy S R g hg ht hχ hinf
    (fun p hp => ho p (hout p hp)) (by
      rintro (_ | (j|i)) hi
      · exact (hi rfl).elim
      · exact ⟨t j,hb j⟩
      · exact ⟨s i,hs i⟩)
  exact KPTracePlace.ProductComparison.separate (fun i => C.tracePlace (d i))
    (fun i => C.modelWeight S (d i)) (Set.range q) z s t h₀ (fun j => ⟨j,rfl⟩)
    (by rintro i ⟨j,hj⟩; cases hj)
    (fun i => C.modelWeight_twist S (a i) (s i) (hs i))
    (fun j => C.modelWeight_twist S (b j) (t j) (hb j)) H

end KPTraceCoverData

/-- The normalized product comparison needed over totally complex fields. -/
def KPRadialProductStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty),
    1 < n → ∀ r : ℕ, 0 < r → ∀ (c : ℤ) (C : KPTraceCoverData hζ (r+1) c)
      [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
      (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure], C.RadialProduct μC

def KPRadialProductReductionStatement : Prop :=
  KPRadialProductStatement → KPSquareIntegrableLiftExistenceStatement

theorem kpRadialProductReduction : KPRadialProductReductionStatement := by
  intro h
  apply kpRadialRegularReduction
  intro K _ _ _ _ n _ hζ hn r hr c C _ _ μC _
  exact C.regular_of_product (h K n hζ hn r hr c C μC)

#check KPTraceCoverData.RadialProduct
#check KPRadialProductStatement
#check KPRadialProductReductionStatement
end Langlands.KazhdanPatterson
