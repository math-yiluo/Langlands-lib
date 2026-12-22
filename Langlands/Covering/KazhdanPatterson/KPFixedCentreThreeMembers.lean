import Langlands.Covering.KazhdanPatterson.KPFixedCentreCommonTypes

/-! # An alternative for global lifting with three distinguished places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open Classification (HasScalarCharacter)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
open KTheory Global NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {S₀ : Finset (Global.FinitePlace K)}
local notation "F" => fun v : S₀ => (HeightOneSpectrum.adicAbv K v.val).Completion
local notation "G" => fun v : S₀ => GeneralLinear (r+1) ((F) v)
local notation "T" => fun v : S₀ => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "E" => fun v : S₀ => ((T) v).Extension
local notation "κ" => fun v : S₀ => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.val 0 C.hc C.ρ
local notation "H" => fun v : S₀ => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val
local notation "ε" => fun v : S₀ => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
local notation "D" => C.datum
local notation "Z" => Subgroup.center (D).cocycle.Extension
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
open GeneralLinear.Iwasawa (diagonalUnits)
private local instance (v : S₀) : CharZero ((F) v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
private local instance (v : S₀) : MeasurableSpace ((G) v) := borel _
private local instance (v : S₀) : BorelSpace ((G) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((F) v)ˣ := borel _
private local instance (v : S₀) : BorelSpace ((F) v)ˣ := ⟨rfl⟩
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
local notation "σ" => C.rationalLift

local notation "P" => Global.FinitePlace K
local notation "Tw" => fun v : P => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)
local notation "L" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ S
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)

/-- A lift with precisely the indicated failures of the local character
identity. At every failure the component still has an elliptic star value. -/
def HasExactExceptions (B : Finset P) (X : A) : Prop :=
  IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val X ∧ HasKPCentralAction δ hδ Ω X ∧
    C.LiftsOutside e S hδ B X ∧ ∀ v ∈ B, ¬ (L) v X ∧ C.HasEllipticStarComponent v Ω hδ X

/-- The two subspaces have a common irreducible isotypic model at `v`. -/
def ShareLocalType (v : P) (X Y : A) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (π : Representation ℂ ((Tw) v).Extension U),
    π.IsIrreducible ∧ IsKPL2RightTranslationIsotypic δ hδ π ((ι) v) X ∧
      IsKPL2RightTranslationIsotypic δ hδ π ((ι) v) Y

/-- Every periodic test detecting `X` at `v` also detects a member of
`B` with negative real part of the ratio of traces. -/
def HasPeriodicCancellation (v : P) (X : A) (B : Set A) : Prop :=
  ∃ R : LocalSplitData (projection ((Tw) v)),
    letI := R.topology
    letI := R.isTopologicalGroup
    letI := R.t2Space
    letI := R.locallyCompactSpace
    letI := R.totallyDisconnectedSpace
    letI : MeasurableSpace ((Tw) v).Extension := borel _
    haveI : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
    ∃ (μ : Measure ((Tw) v).Extension) (_ : μ.IsHaarMeasure),
    let χ := kpIsotypicCharacter μ hδ ((ι) v)
    (∃ t, IsKPEllipticPeriodTest ((Tw) v) t ∧ χ X t ≠ 0) ∧
      ∀ t, IsKPEllipticPeriodTest ((Tw) v) t → χ X t ≠ 0 →
        ∃ Y ∈ B, (χ Y t / χ X t).re < 0

/-- Two members miss one place each. The first admits cancellations at
`w` by members missing both places and sharing its type at `b`. -/
def HasThreeExceptionalMembers (b w : P) (𝓑 : Set A) : Prop :=
  ∃ X ∈ 𝓑, ∃ Y ∈ 𝓑, C.HasExactExceptions hδ Ω e S {b} X ∧
    C.HasExactExceptions hδ Ω e S {w} Y ∧ C.HasPeriodicCancellation hδ w X
      {Z' ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b,w} Z' ∧ C.ShareLocalType hδ b X Z'}

/-- Apply the two type comparisons to the same family. Either some member
lifts everywhere or the two one-place failures force a third member for
each detecting periodic test. -/
theorem HasCommonTypeComparisons.alternative (a b w : S₀) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S (R v) Ω (ρ v) (τ v))
    (hb : IsEssentiallySquareIntegrable (τ b)) (hw : IsEssentiallySquareIntegrable (τ w))
    (hmb : C.HasFreePlaceTransfer R a b) (hmw : C.HasFreePlaceTransfer R a w)
    (𝓑 : Set A) (h : C.HasCommonTypeComparisons Ω e S a τ R ρ ht hδ 𝓑) :
    (∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S ∅ X) ∨ C.HasThreeExceptionalMembers hδ Ω e S b.val w.val 𝓑 := by
  let : ∀ v : S₀, TopologicalSpace ((E) v) := fun v => (R v).topology
  let : ∀ v : S₀, MeasurableSpace ((E) v) := fun _ => borel _
  have : ∀ v : S₀, IsTopologicalGroup ((E) v) := fun v => (R v).isTopologicalGroup
  have : ∀ v : S₀, T2Space ((E) v) := fun v => (R v).t2Space
  have : ∀ v : S₀, LocallyCompactSpace ((E) v) := fun v => (R v).locallyCompactSpace
  have : ∀ v : S₀, TotallyDisconnectedSpace ((E) v) := fun v => (R v).totallyDisconnectedSpace
  have : ∀ v : S₀, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
  obtain ⟨μ,hμ,I,X,U,_,_,π,hπ,hX,hmod,hp⟩ := h
  let M := fun v (i : I) => Nonempty ((π i v).Equiv (ρ v))
  have hir := fun i v => (hmod i v).2
  have hiρ := fun v => (ht v).2.2.1
  have hl (v : S₀) (i : I) : (L) v.val (X i).val ↔ M v i :=
    C.globalLift_iff_target_equiv v.val e S (R v) Ω (ρ v) (τ v) (ht v) (π i v)
      (hX i).2.1 (hπ i v) (hmod i v).2 (hmod i v).1
  have outside (i : I) (B : Finset P) (hi : ∀ v : S₀, v.val ∉ B → M v i) :
      C.LiftsOutside e S hδ B (X i).val := by
    rintro ⟨v,hv⟩
    by_cases hm : v ∈ S₀
    · exact (hl ⟨v,hm⟩ i).mpr (hi ⟨v,hm⟩ hv)
    exact (hX i).2.2 ⟨v,hm⟩
  have star (v : S₀) (i : I) (t : SchwartzBruhat ((E) v)) (hp : IsKPEllipticPeriodTest ((T) v) t)
      (hne : Character.distribution (μ v) (π i v) (hπ i v) t ≠ 0) :
      C.HasEllipticStarComponent v.val Ω hδ (X i).val := by
    obtain ⟨hu,hg⟩ := kpTraceIsotypic C v.val (hX i).1 _ (hmod i v).1 (hmod i v).2
    have hc := (hX i).2.1.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v.val (hmod i v).1 (hmod i v).2
    refine ⟨R v,U i v,_,_,π i v,⟨hπ i v,(hmod i v).2,(hmod i v).1,hu,hc,hg⟩,?_⟩
    have hs : Function.support t ⊆ kpEllipticPowerLocus ((T) v) := by
      obtain ⟨L',hL,g,z,l,hper,he⟩ := hp
      rw [he]
      apply kpCosetTest_support
      simpa only [pow_one] using hper.2.2 1 (Nat.coprime_one_left l)
    exact @hasKPEllipticStarValue_of_trace ((F) v) _ _ _ _ _ (r+1) n _
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v.val)
      (kpFinitePlace_natCast_ne_zero v.val) (kpFinitePlace_rootsOfUnity_pow v.val)
      ((H) v) (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl v.val)) (kpFinitePlaceKernelCharacter hζ v.val C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v.val C.ρ C.hcoeff)
      (R v) (μ v) (hμ v) ((ε) v) (U i v) _ _ (π i v) (hπ i v) (hmod i v).2 hg t hs hne
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have fails (v : S₀) (i : I) (hi : ∀ x, x ≠ v → M x i) : ¬ M v i := by
    intro hv
    apply hn
    refine ⟨(X i).val,(X i).property,(hX i).1,(hX i).2.1,outside i ∅ ?_,by simp⟩
    intro x _
    by_cases hx : x = v
    · subst x; exact hv
    exact hi x hx
  obtain ⟨⟨y,hy,hny⟩,pb⟩ := hp b hab hb hmb
  obtain ⟨⟨t,ht',hnt⟩,pw⟩ := hp w haw hw hmw
  obtain ⟨i,hi,hib⟩ := (pb y hy hny).select hir hiρ hab
  obtain ⟨j,hj,hjw⟩ := (pw t ht' hnt).select hir hiρ haw
  have hni := fails b i hi
  have hnj := fails w j hj
  have hsb := star b i y hy hib
  have hsw := star w j t ht' hjw
  refine ⟨(X i).val,(X i).property,(X j).val,(X j).property,?_,?_,?_⟩
  · refine ⟨(hX i).1,(hX i).2.1,outside i _ ?_,?_⟩
    · intro v hv
      exact hi v (fun h => hv (Finset.mem_singleton.mpr (congrArg Subtype.val h)))
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact ⟨fun h => hni ((hl b i).mp h),hsb⟩
  · refine ⟨(hX j).1,(hX j).2.1,outside j _ ?_,?_⟩
    · intro v hv
      exact hj v (fun h => hv (Finset.mem_singleton.mpr (congrArg Subtype.val h)))
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact ⟨fun h => hnj ((hl w j).mp h),hsw⟩
  obtain ⟨ei⟩ := hi w hbw.symm
  have heq : kpIsotypicCharacter (μ w) hδ ((ι) w.val) (X i).val =
      Character.distribution (μ w) (ρ w) (ht w).2.2.2.2.2.choose := by
    rw [kpIsotypicCharacter_eq (μ w) (hπ i w) (hmod i w).1 (hmod i w).2]
    exact Character.distribution_eq_of_equivariant (μ w) (π i w) (hπ i w) (ρ w) _
      ei.toLinearEquiv (fun g v => LinearMap.congr_fun (ei.isIntertwining' g) v)
  refine ⟨R w,μ w,hμ w,⟨t,ht',?_⟩,?_⟩
  · rw [heq]; exact hnt
  intro f hf hfi
  rw [heq] at hfi
  obtain ⟨k,hki,hnkw,_,hkw,hneg⟩ := (pw f hf hfi).variation hir hiρ haw i (hi a hab.symm)
    (hi w hbw.symm) ⟨b,hab,hbw,hni⟩
  obtain ⟨ek⟩ := hki b hbw
  have hnkb : ¬ M b k := fun ⟨eb⟩ => hni ⟨ek.symm.trans eb⟩
  have hkb : Character.distribution (μ b) (π k b) (hπ k b) y ≠ 0 := by
    rw [Character.distribution_eq_of_equivariant (μ b) (π k b) (hπ k b) (π i b) (hπ i b)
      ek.toLinearEquiv (fun g v => LinearMap.congr_fun (ek.isIntertwining' g) v)]
    exact hib
  refine ⟨(X k).val,⟨(X k).property,⟨(hX k).1,(hX k).2.1,outside k _ ?_,?_⟩,
    ⟨U i b,_,_,π i b,(hmod i b).2,(hmod i b).1,(hmod k b).1.of_equiv ek⟩⟩,?_⟩
  · intro v hv
    have hvb : v ≠ b := fun h => hv (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h)))
    have hvw : v ≠ w := fun h => hv (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_singleton.mpr (congrArg Subtype.val h))))
    obtain ⟨e₁⟩ := hki v hvw
    obtain ⟨e₂⟩ := hi v hvb
    exact ⟨e₁.trans e₂⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with hv|hv
    · rw [hv]
      exact ⟨fun h => hnkb ((hl b k).mp h),star b k y hy hkb⟩
    · rw [Finset.mem_singleton.mp hv]
      exact ⟨fun h => hnkw ((hl w k).mp h),star w k f hf hkw⟩
  · rw [kpIsotypicCharacter_eq (μ w) (hπ k w) (hmod k w).1 (hmod k w).2,
      kpIsotypicCharacter_eq (μ w) (hπ i w) (hmod i w).1 (hmod i w).2]
    exact hneg

end KPTraceCoverData
end Langlands.KazhdanPatterson
