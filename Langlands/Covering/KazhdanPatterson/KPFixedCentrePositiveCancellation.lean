import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveElliptic
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositivePaired
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePairedCriterion

/-! # Positive paired cancellation in a common family of discrete representations -/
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
/-- Two single failures supply the reference characters at the places
where they lift. The three index sets count copies with the prescribed
failures, and both trace identities use the same double indices. -/
def HasPositivePairedCancellation (b w : P) (𝓑 : Set A) : Prop :=
  ∃ (I : Type) (X : I → 𝓑) (B W J : Set I),
    (∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i).val ∧
      HasKPCentralAction δ hδ Ω (X i).val) ∧
    (∀ i ∈ B, C.LiftsOutside e S hδ {b} (X i).val ∧ ¬ (L) b (X i).val) ∧
    (∀ i ∈ W, C.LiftsOutside e S hδ {w} (X i).val ∧ ¬ (L) w (X i).val) ∧
    (∀ i ∈ J, C.LiftsOutside e S hδ {b,w} (X i).val ∧ ¬ (L) b (X i).val ∧ ¬ (L) w (X i).val) ∧
    ∃ i ∈ B, ∃ j ∈ W,
    ∃ R : LocalSplitData (projection ((Tw) b)), ∃ R' : LocalSplitData (projection ((Tw) w)),
      letI := R.topology
      letI := R.isTopologicalGroup
      letI := R.t2Space
      letI := R.locallyCompactSpace
      letI := R.totallyDisconnectedSpace
      letI : MeasurableSpace ((Tw) b).Extension := borel _
      haveI : BorelSpace ((Tw) b).Extension := ⟨rfl⟩
      letI := R'.topology
      letI := R'.isTopologicalGroup
      letI := R'.t2Space
      letI := R'.locallyCompactSpace
      letI := R'.totallyDisconnectedSpace
      letI : MeasurableSpace ((Tw) w).Extension := borel _
      haveI : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
      ∃ (μ : Measure ((Tw) b).Extension) (_ : μ.IsHaarMeasure)
        (ν : Measure ((Tw) w).Extension) (_ : ν.IsHaarMeasure),
      let χ := fun k => kpIsotypicCharacter μ hδ ((ι) b) (X k).val
      let ψ := fun k => kpIsotypicCharacter ν hδ ((ι) w) (X k).val
      HasKPPositivePairedTrace (kpEllipticPowerLocus ((Tw) b)) (kpEllipticPowerLocus ((Tw) w))
        (χ j) (ψ i) χ ψ B W J

/-- When there is no full lift, the target fibre consists of single
failures. Its value at one detecting test determines the positive scalar. -/
theorem HasPositiveEllipticComparisons.positivePairedCancellation (a b w : S₀) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S (R v) Ω (ρ v) (τ v))
    (hb : IsEssentiallySquareIntegrable (τ b)) (hw : IsEssentiallySquareIntegrable (τ w))
    (hmb : C.HasFreePlaceTransfer R a b) (hmw : C.HasFreePlaceTransfer R a w)
    (𝓑 : Set A) (h : C.HasPositiveEllipticComparisons Ω e S a τ R ρ ht hδ 𝓑)
    (hn : ¬ ∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S ∅ X) :
    C.HasPositivePairedCancellation hδ Ω e S b.val w.val 𝓑 := by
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
  have noFull : ¬ ∃ i, ∀ v, M v i := by
    rintro ⟨i,hi⟩
    exact hn ⟨(X i).val,(X i).property,(hX i).1,(hX i).2.1,outside i ∅ (fun v _ => hi v),by simp⟩
  let Single (v : S₀) := {i | ∀ u, u ≠ v → M u i}
  let Double (v u : S₀) := {i | (∀ x, x ≠ v → x ≠ u → M x i) ∧ ¬ M v i ∧ ¬ M u i}
  have single (v : S₀) (i : I) (hi : i ∈ Single v) :
      C.LiftsOutside e S hδ {v.val} (X i).val ∧ ¬ (L) v.val (X i).val := by
    refine ⟨outside i _ (fun t ht => hi t fun h => ht (Finset.mem_singleton.mpr (congrArg Subtype.val h))),?_⟩
    intro hv
    apply noFull
    refine ⟨i,fun u => ?_⟩
    by_cases h : u = v
    · subst u; exact (hl v i).mp hv
    exact hi u h
  have double (i : I) (hi : i ∈ Double b w) : C.LiftsOutside e S hδ {b.val,w.val} (X i).val ∧
      ¬ (L) b.val (X i).val ∧ ¬ (L) w.val (X i).val := by
    refine ⟨outside i _ ?_,fun h => hi.2.1 ((hl b i).mp h),fun h => hi.2.2 ((hl w i).mp h)⟩
    intro t ht
    exact hi.1 t (fun h => ht (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))))
      (fun h => ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h)))))
  have pb := hp b hab hb hmb
  have pw := hp w haw hw hmw
  obtain ⟨y,hy,hpy⟩ := pb.1
  obtain ⟨t,ht',hqt⟩ := pw.1
  obtain ⟨i,hi,_⟩ := (pb.2 y hy hpy).1.select hir hiρ hab
  obtain ⟨j,hj,_⟩ := (pw.2 t ht' hqt).1.select hir hiρ haw
  refine ⟨I,X,Single b,Single w,Double b w,fun k => ⟨(hX k).1,(hX k).2.1⟩,single b,single w,double,
    i,hi,j,hj,R b,R w,μ b,hμ b,μ w,hμ w,?_⟩
  let χ (v : S₀) (k : I) := kpIsotypicCharacter (μ v) hδ ((ι) v.val) (X k).val
  let p (v : S₀) := Character.distribution (μ v) (ρ v) (ht v).2.2.2.2.2.choose
  let tr (v : S₀) (k : I) := Character.distribution (μ v) (π k v) (hπ k v)
  have eq (v : S₀) : χ v = tr v := funext fun k =>
    kpIsotypicCharacter_eq (μ v) (hπ k v) (hmod k v).1 (hmod k v).2
  have tgt (v : S₀) (k : I) (hk : M v k) : tr v k = p v := by
    obtain ⟨f⟩ := hk
    exact Character.distribution_eq_of_equivariant (μ v) (π k v) (hπ k v) (ρ v)
      (ht v).2.2.2.2.2.choose f.toLinearEquiv (fun g x => LinearMap.congr_fun (f.isIntertwining' g) x)
  change HasKPPositivePairedTrace (kpEllipticPowerLocus ((T) b)) (kpEllipticPowerLocus ((T) w))
    (χ b j) (χ w i) (χ b) (χ w) (Single b) (Single w) (Double b w)
  rw [eq b,eq w,tgt b j (hj b hbw),tgt w i (hi w hbw.symm)]
  refine HasKPPositivePairedTrace.of_scale ?_ hy hpy (pb.2 y hy hpy).2
  have eb := fun f hf hn => (pb.2 f hf hn).1
  have ew := fun g hg hn => (pw.2 g hg hn).1
  refine ⟨kpMixedCancellation hir hiρ hab haw hbw noFull pb.1 eb pw.1 ew,?_⟩
  have swap : Double b w = Double w b := by
    ext k
    exact ⟨fun h => ⟨fun v hv hv' => h.1 v hv' hv,h.2.2,h.2.1⟩,
      fun h => ⟨fun v hv hv' => h.1 v hv' hv,h.2.2,h.2.1⟩⟩
  rw [swap]
  exact kpMixedCancellation hir hiρ haw hab hbw.symm noFull pw.1 ew pb.1 eb

end KPTraceCoverData
end Langlands.KazhdanPatterson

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
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation Filter
open scoped _root_.InnerProductSpace
local notation "P" => Global.FinitePlace K
local notation "F" => fun v : P => (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => fun v : P => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "κ" => fun v : P => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => fun v : P => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "ε" => fun v : P => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "D" => C.datum
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "σ" => C.rationalLift
private local instance (v : P) : Fintype (rootsOfUnity n ((F) v)) := Fintype.ofFinite _
private local instance (v : P) : CharZero ((F) v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
private local instance (v : P) : MeasurableSpace (GeneralLinear (r+1) ((F) v)) := borel _
private local instance (v : P) : BorelSpace (GeneralLinear (r+1) ((F) v)) := ⟨rfl⟩
private local instance (v : P) : MeasurableSpace ((F) v)ˣ := borel _
private local instance (v : P) : BorelSpace ((F) v)ˣ := ⟨rfl⟩

/-- Given local lifts, matched powers and switching transfer, the absence
of a full member forces the two paired identities on the family. -/
theorem lift_or_positivePairedCancellation (hr : 0 < r)
    (S : KPLinearIndex K r)
    (hpw : C.HasMatchedSourcePowers S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    (hχ : S.val.HasCentralCharacter χ)
    (hΩ : letI := C.topology; IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (a b w : P) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (e : ∀ v : P, FiniteCompletion K v ≃+* (F) v)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (u : K), e v (algebraMap K (FiniteCompletion K v) u) = algebraMap K ((F) v) u)
    (hl : C.HasFiniteCharacterLifts e S.val Ω)
    (hsc : HasKPSupercuspidalSource a (e a) S.val) (hsq : HasKPAuxiliaryDiscreteSeries b (e b) S.val)
    (hsw : HasKPAuxiliaryDiscreteSeries w (e w) S.val) (hm : C.HasSwitchingTransfer S a b w) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → IsFiniteMeasure δ →
    ∀ (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))),
    (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) →
    𝓑.Pairwise (fun X Y => X ⟂ Y) → (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) →
    (∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S.val ∅ X) ∨ C.HasPositivePairedCancellation hδ Ω e S.val b w 𝓑 := by
  let := C.topology
  have hf := eventually_cofinite.mp (IsKPOrdinaryGood.cofinite (n := n) S)
  let Y := insert a (insert b (insert w hf.toFinset))
  let i : Y := ⟨a,Finset.mem_insert_self ..⟩
  let j : Y := ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
  let k : Y := ⟨w,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))⟩
  have hji : j ≠ i := fun h => hab (congrArg Subtype.val h)
  have hki : k ≠ i := fun h => haw (congrArg Subtype.val h)
  have hjk : j ≠ k := fun h => hbw (congrArg Subtype.val h)
  have hout (v : P) (hv : v ∉ Y) : IsKPOrdinaryGood n S v := by
    by_contra hn
    exact hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hf.mem_toFinset.mpr hn))))
  choose R V gV mV A gA mA ρ τ ht using fun v : Y => hl v.val
  have hR (v : Y) (ha : v ≠ i) : HasKPDetPowerTransfer (kpFinitePlace_natCast_ne_zero v.val)
      ((κ) v.val) ((H) v.val) c (R v) ((ε) v.val) := by
    have hva : v.val ≠ a := fun h => ha (Subtype.ext h)
    have hbad : v.val = b ∨ v.val = w ∨ ¬ IsKPOrdinaryGood n S v.val := by
      have hv : v.val = b ∨ v.val = w ∨ v.val ∈ hf.toFinset := by
        simpa only [Y, Finset.mem_insert, hva, false_or] using v.property
      exact hv.imp_right fun h => h.imp_right (fun h' => hf.mem_toFinset.mp h')
    obtain ⟨R',hR⟩ := hm v.val hva hbad
    exact C.detPowerTransfer_change_split v.val R' (R v) hR
  have ha : GeneralLinear.IsSupercuspidal (τ i) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsc
    obtain ⟨f⟩ := hπ.nonempty_equiv (e a) (ht i).1 hi (ht i).2.2.2.2.1
    exact GeneralLinear.isSupercuspidal_of_equiv f hc
  have hb : IsEssentiallySquareIntegrable (τ j) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsq
    obtain ⟨f⟩ := hπ.nonempty_equiv (e b) (ht j).1 hi (ht j).2.2.2.2.1
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hc
  have hw : IsEssentiallySquareIntegrable (τ k) := by
    obtain ⟨U,_,_,π,hπ,hi,hc⟩ := hsw
    obtain ⟨f⟩ := hπ.nonempty_equiv (e w) (ht k).1 hi (ht k).2.2.2.2.1
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hc
  intro δ hδ hn hfin 𝓑 hB ho hd
  have hfam := C.positiveEllipticComparisons hr S hpw hχ hΩ (fun v hv => (hout v hv).2)
    (fun v hv => (hout v hv).1) i e he heK τ R ρ ht ha hδ hn hfin 𝓑 hB ho hd
  have transfer (v : Y) : C.HasFreePlaceTransfer R i v := fun t ht _ => hR t ht
  apply or_iff_not_imp_left.mpr
  exact hfam.positivePairedCancellation C hδ Ω e S.val i j k hji hki hjk τ R ρ ht hb hw (transfer j) (transfer k) 𝓑

end KPTraceCoverData
end Langlands.KazhdanPatterson
