import Langlands.Covering.KazhdanPatterson.KPFixedCentreCommonElliptic
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteElliptic

/-! # A finiteness criterion for eliminating exact exceptions -/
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

/-- The double exceptions sharing the type at `b` of a given member. -/
def doubleExceptions (b w : P) (𝓑 : Set A) (X : A) : Set A :=
  {Y ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b,w} Y ∧ C.ShareLocalType hδ b X Y}

/-- Among the members missing only `b`, keep those whose double exceptions
fail the finite elliptic type condition at `w`. Require finite elliptic
types at `b` only on this remaining family. -/
def HasFiniteExceptionalTypes (b w : P) (𝓑 : Set A) : Prop :=
  C.HasFiniteEllipticTypes b hδ {X ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b} X ∧
    ¬ C.HasFiniteEllipticTypes w hδ (C.doubleExceptions hδ Ω e S b w 𝓑 X)}

/-- It suffices to have finite elliptic types among all the single exceptions. -/
theorem HasFiniteExceptionalTypes.of_single (b w : P) (𝓑 : Set A)
    (h : C.HasFiniteEllipticTypes b hδ {X ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b} X}) :
    C.HasFiniteExceptionalTypes hδ Ω e S b w 𝓑 := by
  refine ⟨fun X hx => h.1 X ⟨hx.1,hx.2.1⟩,?_⟩
  intro R ν hν
  exact (h.2 R ν).subset (Set.image_mono fun _ hx => ⟨hx.1,hx.2.1⟩)

/-- Alternatively the condition on each family of double exceptions
suffices by itself, without a uniform bound on the different families. -/
theorem HasFiniteExceptionalTypes.of_double (b w : P) (𝓑 : Set A)
    (h : ∀ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S {b} X →
      C.HasFiniteEllipticTypes w hδ (C.doubleExceptions hδ Ω e S b w 𝓑 X)) :
    C.HasFiniteExceptionalTypes hδ Ω e S b w 𝓑 := by
  unfold HasFiniteExceptionalTypes
  have he : {X ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b} X ∧
      ¬ C.HasFiniteEllipticTypes w hδ (C.doubleExceptions hδ Ω e S b w 𝓑 X)} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun X hx => hx.2.2 (h X hx.1 hx.2.1))
  rw [he]
  refine ⟨fun _ hx => (Set.notMem_empty _ hx).elim,?_⟩
  intro R ν hν
  rw [Set.image_empty]
  exact Set.finite_empty

/-- Choose a test at `b` excluding the remaining one-place exceptions.
If the selected member still misses `b`, a test at `w` annihilates
all its double exceptions, contradicting the variation identity. -/
theorem HasCommonEllipticComparisons.lift (a b w : S₀) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S (R v) Ω (ρ v) (τ v))
    (hb : IsEssentiallySquareIntegrable (τ b)) (hw : IsEssentiallySquareIntegrable (τ w))
    (hmb : C.HasFreePlaceTransfer R a b) (hmw : C.HasFreePlaceTransfer R a w)
    (𝓑 : Set A) (h : C.HasCommonEllipticComparisons Ω e S a τ R ρ ht hδ 𝓑)
    (huΩ : ∀ z, ‖(Ω z : ℂ)‖ = 1) (hfin : C.HasFiniteExceptionalTypes hδ Ω e S b.val w.val 𝓑) :
    ∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S ∅ X := by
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
  by_contra hn
  have fails (v : S₀) (i : I) (hi : ∀ x, x ≠ v → M x i) : ¬ M v i := by
    intro hv
    apply hn
    refine ⟨(X i).val,(X i).property,(hX i).1,(hX i).2.1,outside i ∅ ?_,by simp⟩
    intro x _
    by_cases hx : x = v
    · subst x; exact hv
    exact hi x hx
  let B := {Y ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b.val} Y ∧
    ¬ C.HasFiniteEllipticTypes w.val hδ (C.doubleExceptions hδ Ω e S b.val w.val 𝓑 Y)}
  have hB : C.HasFiniteEllipticTypes b.val hδ B := hfin
  obtain ⟨y,hy,hny,hkill⟩ := hB.avoiding C b.val hδ e S huΩ
    (fun Y hY => ⟨hY.2.1.2.1,(hY.2.1.2.2.2 b.val (Finset.mem_singleton_self _)).1⟩)
    (R b) (ρ b) (τ b) (ht b) hb (μ b)
  obtain ⟨i,hi,hib⟩ := ((hp b hab hb hmb).2 y hy hny).select hir hiρ hab
  have hni := fails b i hi
  have hex : C.HasExactExceptions hδ Ω e S {b.val} (X i).val := by
    refine ⟨(hX i).1,(hX i).2.1,outside i _ ?_,?_⟩
    · intro v hv
      exact hi v (fun h => hv (Finset.mem_singleton.mpr (congrArg Subtype.val h)))
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact ⟨fun h => hni ((hl b i).mp h),star b i y hy hib⟩
  have hwfin : C.HasFiniteEllipticTypes w.val hδ
      (C.doubleExceptions hδ Ω e S b.val w.val 𝓑 (X i).val) := by
    by_contra hbad
    have hzero := hkill (X i).val ⟨(X i).property,hex,hbad⟩
    rw [kpIsotypicCharacter_eq (μ b) (hπ i b) (hmod i b).1 (hmod i b).2] at hzero
    exact hib hzero
  obtain ⟨f,hf,hfi,hkill'⟩ := hwfin.avoiding C w.val hδ e S huΩ
    (fun Y hY => ⟨hY.2.1.2.1,(hY.2.1.2.2.2 w.val (by simp)).1⟩)
    (R w) (ρ w) (τ w) (ht w) hw (μ w)
  have pw := (hp w haw hw hmw).2
  obtain ⟨k,hki,hnkw,_,hkw,_⟩ := (pw f hf hfi).variation hir hiρ haw i (hi a hab.symm)
    (hi w hbw.symm) ⟨b,hab,hbw,hni⟩
  obtain ⟨ek⟩ := hki b hbw
  have hnkb : ¬ M b k := fun ⟨eb⟩ => hni ⟨ek.symm.trans eb⟩
  have hkb : Character.distribution (μ b) (π k b) (hπ k b) y ≠ 0 := by
    rw [Character.distribution_eq_of_equivariant (μ b) (π k b) (hπ k b) (π i b) (hπ i b)
      ek.toLinearEquiv (fun g v => LinearMap.congr_fun (ek.isIntertwining' g) v)]
    exact hib
  apply hkw
  change Character.distribution (μ w) (π k w) (hπ k w) f = 0
  rw [← kpIsotypicCharacter_eq (μ w) (hπ k w) (hmod k w).1 (hmod k w).2]
  apply hkill' (X k).val
  refine ⟨(X k).property,⟨(hX k).1,(hX k).2.1,outside k _ ?_,?_⟩,
    ⟨U i b,_,_,π i b,(hmod i b).2,(hmod i b).1,(hmod k b).1.of_equiv ek⟩⟩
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

end KPTraceCoverData
end Langlands.KazhdanPatterson
