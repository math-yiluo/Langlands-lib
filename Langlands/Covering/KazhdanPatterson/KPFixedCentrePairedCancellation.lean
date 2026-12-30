import Langlands.Covering.KazhdanPatterson.KPFixedCentrePairedTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreIntegralControl

/-! # Paired sums of isotypic characters -/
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
/-- In a family with repetitions, `B,W,J` count copies with failures
precisely at `b`, at `w`, and at both places, respectively. Distinguished
single failures give the two target characters at the opposite places. -/
def HasPairedCancellation (b w : P) (𝓑 : Set A) : Prop :=
  ∃ (I : Type) (X : I → 𝓑) (B W J : Set I),
    (∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i).val ∧
      HasKPCentralAction δ hδ Ω (X i).val) ∧
    (∀ i ∈ B, C.LiftsOutside e S hδ {b} (X i).val ∧ ¬ (L) b (X i).val) ∧
    (∀ i ∈ W, C.LiftsOutside e S hδ {w} (X i).val ∧ ¬ (L) w (X i).val) ∧
    (∀ i ∈ J, C.LiftsOutside e S hδ {b,w} (X i).val ∧ ¬ (L) b (X i).val ∧ ¬ (L) w (X i).val) ∧
    ∃ i ∈ B, C.HasExactExceptions hδ Ω e S {b} (X i).val ∧
    ∃ j ∈ W, C.HasExactExceptions hδ Ω e S {w} (X j).val ∧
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
      HasKPPairedTrace (kpEllipticPowerLocus ((Tw) b)) (kpEllipticPowerLocus ((Tw) w))
        (χ j) (ψ i) χ ψ B W J

/-- With common comparisons and no full lift, both sums use the same
copies. Neither comparison needs finiteness of opposite types. -/
theorem HasCommonEllipticComparisons.pairedCancellation (a b w : S₀) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S (R v) Ω (ρ v) (τ v))
    (hb : IsEssentiallySquareIntegrable (τ b)) (hw : IsEssentiallySquareIntegrable (τ w))
    (hmb : C.HasFreePlaceTransfer R a b) (hmw : C.HasFreePlaceTransfer R a w)
    (𝓑 : Set A) (h : C.HasCommonEllipticComparisons Ω e S a τ R ρ ht hδ 𝓑)
    (hn : ¬ ∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S ∅ X) :
    C.HasPairedCancellation hδ Ω e S b.val w.val 𝓑 := by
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
  have star (v : S₀) (i : I) (t : SchwartzBruhat ((E) v))
      (hs : Function.support t ⊆ kpEllipticPowerLocus ((T) v))
      (hne : Character.distribution (μ v) (π i v) (hπ i v) t ≠ 0) :
      C.HasEllipticStarComponent v.val Ω hδ (X i).val := by
    obtain ⟨hu,hg⟩ := kpTraceIsotypic C v.val (hX i).1 _ (hmod i v).1 (hmod i v).2
    have hc := (hX i).2.1.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v.val (hmod i v).1 (hmod i v).2
    refine ⟨R v,U i v,_,_,π i v,⟨hπ i v,(hmod i v).2,(hmod i v).1,hu,hc,hg⟩,?_⟩
    exact @hasKPEllipticStarValue_of_trace ((F) v) _ _ _ _ _ (r+1) n _
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v.val)
      (kpFinitePlace_natCast_ne_zero v.val) (kpFinitePlace_rootsOfUnity_pow v.val)
      ((H) v) (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl v.val)) (kpFinitePlaceKernelCharacter hζ v.val C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v.val C.ρ C.hcoeff)
      (R v) (μ v) (hμ v) ((ε) v) (U i v) _ _ (π i v) (hπ i v) (hmod i v).2 hg t hs hne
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
  have pick (v : S₀) (hv : v ≠ a) (hs : IsEssentiallySquareIntegrable (τ v))
      (hm : C.HasFreePlaceTransfer R a v) : ∃ i ∈ Single v, C.HasExactExceptions hδ Ω e S {v.val} (X i).val := by
    obtain ⟨⟨t,ht,hnt⟩,hh⟩ := hp v hv hs hm
    obtain ⟨i,hi,hi'⟩ := (hh t ht hnt).select hir hiρ hv
    refine ⟨i,hi,(hX i).1,(hX i).2.1,(single v i hi).1,?_⟩
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact ⟨(single v i hi).2,star v i t ht hi'⟩
  obtain ⟨i,hi,hbi⟩ := pick b hab hb hmb
  obtain ⟨j,hj,hwj⟩ := pick w haw hw hmw
  refine ⟨I,X,Single b,Single w,Double b w,fun k => ⟨(hX k).1,(hX k).2.1⟩,single b,single w,double,
    i,hi,hbi,j,hj,hwj,R b,R w,μ b,hμ b,μ w,hμ w,?_⟩
  let χ (v : S₀) (k : I) := kpIsotypicCharacter (μ v) hδ ((ι) v.val) (X k).val
  let p (v : S₀) := Character.distribution (μ v) (ρ v) (ht v).2.2.2.2.2.choose
  let tr (v : S₀) (k : I) := Character.distribution (μ v) (π k v) (hπ k v)
  have eq (v : S₀) : χ v = tr v := funext fun k =>
    kpIsotypicCharacter_eq (μ v) (hπ k v) (hmod k v).1 (hmod k v).2
  have tgt (v : S₀) (k : I) (hk : M v k) : tr v k = p v := by
    obtain ⟨f⟩ := hk
    exact Character.distribution_eq_of_equivariant (μ v) (π k v) (hπ k v) (ρ v)
      (ht v).2.2.2.2.2.choose f.toLinearEquiv (fun g x => LinearMap.congr_fun (f.isIntertwining' g) x)
  change HasKPPairedTrace (kpEllipticPowerLocus ((T) b)) (kpEllipticPowerLocus ((T) w))
    (χ b j) (χ w i) (χ b) (χ w) (Single b) (Single w) (Double b w)
  rw [eq b,eq w,tgt b j (hj b hbw),tgt w i (hi w hbw.symm)]
  have pb := hp b hab hb hmb
  have pw := hp w haw hw hmw
  refine ⟨kpMixedCancellation hir hiρ hab haw hbw noFull pb.1 pb.2 pw.1 pw.2,?_⟩
  have swap : Double b w = Double w b := by
    ext k
    exact ⟨fun h => ⟨fun v hv hv' => h.1 v hv' hv,h.2.2,h.2.1⟩,
      fun h => ⟨fun v hv hv' => h.1 v hv' hv,h.2.2,h.2.1⟩⟩
  rw [swap]
  exact kpMixedCancellation hir hiρ haw hab hbw.symm noFull pw.1 pw.2 pb.1 pb.2

/-- Uniqueness forbids the witness matching away from `w`. -/
theorem HasUniqueFiniteLift.no_pairedCancellation {a b w : P} {𝓑 : Set A}
    (h : C.HasUniqueFiniteLift hδ e S Ω a b) (haw : w ≠ a) (hbw : b ≠ w)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S) :
    ¬ C.HasPairedCancellation hδ Ω e S b w 𝓑 := by
  obtain ⟨Y,_,_,hl,hu⟩ := h
  rintro ⟨I,X,B,W,J,_,_,_,_,_,_,_,j,_,⟨hj,hz,ho,hn⟩,_⟩
  have la := ho ⟨a,fun h' => haw (Finset.mem_singleton.mp h').symm⟩
  have lb := ho ⟨b,fun h' => hbw (Finset.mem_singleton.mp h')⟩
  have he := hu (X j).val hj hz (LiftsOutside.eventually C e S hδ ho)
    (C.elliptic_of_auxiliary_lift a hδ e S ha la) (C.elliptic_of_auxiliary_lift b hδ e S hb lb)
  exact (hn w (Finset.mem_singleton_self _)).1 (he.symm ▸ hl w)

end KPTraceCoverData
end Langlands.KazhdanPatterson
