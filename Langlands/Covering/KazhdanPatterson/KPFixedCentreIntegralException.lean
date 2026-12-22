import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticEscape
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFibreRelation

/-! # Integral character relations among exact exceptions -/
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

/-- The character of `X` is visible on elliptic powers. A fixed locally
finite sum of characters from `B` agrees with a negative integral multiple
of this character there. -/
def HasIntegralCancellation (v : P) (X : A) (B : Set A) : Prop :=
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
    (∃ t : SchwartzBruhat ((Tw) v).Extension, Function.support t ⊆ kpEllipticPowerLocus ((Tw) v) ∧
      χ X t ≠ 0) ∧ HasKPIntegralRelation (kpEllipticPowerLocus ((Tw) v)) (χ X) (χ '' B)

/-- Keep just the single exceptions for which double exceptions with the
same type at `b` give integral cancellation at `w` and fail the finite
elliptic type condition there. -/
def integralExceptions (b w : P) (𝓑 : Set A) : Set A :=
  {X ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b} X ∧
    ¬ C.HasFiniteEllipticTypes w hδ (C.doubleExceptions hδ Ω e S b w 𝓑 X) ∧
    C.HasIntegralCancellation hδ w X (C.doubleExceptions hδ Ω e S b w 𝓑 X)}

/-- Finiteness at `b` is needed only on the single exceptions admitting
such integral relations. -/
def HasFiniteIntegralExceptions (b w : P) (𝓑 : Set A) : Prop :=
  C.HasFiniteEllipticTypes b hδ (C.integralExceptions hδ Ω e S b w 𝓑)

theorem HasFiniteExceptionalTypes.integral {b w : P} {𝓑 : Set A}
    (h : C.HasFiniteExceptionalTypes hδ Ω e S b w 𝓑) :
    C.HasFiniteIntegralExceptions hδ Ω e S b w 𝓑 := by
  have sub : C.integralExceptions hδ Ω e S b w 𝓑 ⊆ {X ∈ 𝓑 |
      C.HasExactExceptions hδ Ω e S {b} X ∧ ¬ C.HasFiniteEllipticTypes w hδ
        (C.doubleExceptions hδ Ω e S b w 𝓑 X)} := fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩
  refine ⟨fun X hx => h.1 X (sub hx),?_⟩
  intro R ν hν
  exact (h.2 R ν).subset (Set.image_mono sub)

/-- A full member exists provided that only finitely many elliptic types
occur at `b` among the single exceptions supporting the integral relations. -/
theorem HasCommonEllipticComparisons.lift_of_integral (a b w : S₀) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S (R v) Ω (ρ v) (τ v))
    (hb : IsEssentiallySquareIntegrable (τ b)) (hw : IsEssentiallySquareIntegrable (τ w))
    (hmb : C.HasFreePlaceTransfer R a b) (hmw : C.HasFreePlaceTransfer R a w)
    (𝓑 : Set A) (h : C.HasCommonEllipticComparisons Ω e S a τ R ρ ht hδ 𝓑)
    (huΩ : ∀ z, ‖(Ω z : ℂ)‖ = 1) (hfin : C.HasFiniteIntegralExceptions hδ Ω e S b.val w.val 𝓑) :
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
  let B := C.integralExceptions hδ Ω e S b.val w.val 𝓑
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
  let W := C.doubleExceptions hδ Ω e S b.val w.val 𝓑 (X i).val
  have pw := hp w haw hw hmw
  have hrel := ((hp b hab hb hmb).2 y hy hny).fibreRelation hir hiρ hab haw hbw
    (hi a hab.symm) hib hni (hi w hbw.symm) pw.1 pw.2
  obtain ⟨ei⟩ := hi w hbw.symm
  let χ := kpIsotypicCharacter (μ w) hδ ((ι) w.val)
  have hh : HasKPIntegralRelation (kpEllipticPowerLocus ((T) w))
      (Character.distribution (μ w) (π i w) (hπ i w)) (χ '' W) := by
    apply hrel.integral (hir i w)
    rintro k hki hne ⟨f,hf,hkw⟩
    have hnkw : ¬ M w k := fun ⟨ew⟩ => hne ⟨ew.trans ei.symm⟩
    obtain ⟨ek⟩ := hki b hbw
    have hnkb : ¬ M b k := fun ⟨eb⟩ => hni ⟨ek.symm.trans eb⟩
    have hkb : Character.distribution (μ b) (π k b) (hπ k b) y ≠ 0 := by
      rw [Character.distribution_eq_of_equivariant (μ b) (π k b) (hπ k b) (π i b) (hπ i b)
        ek.toLinearEquiv (fun g v => LinearMap.congr_fun (ek.isIntertwining' g) v)]
      exact hib
    refine ⟨(X k).val,?_,kpIsotypicCharacter_eq (μ w) (hπ k w) (hmod k w).1 (hmod k w).2⟩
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
  have hcancel : C.HasIntegralCancellation hδ w.val (X i).val W := by
    refine ⟨R w,μ w,hμ w,?_⟩
    dsimp only
    rw [kpIsotypicCharacter_eq (μ w) (hπ i w) (hmod i w).1 (hmod i w).2]
    refine ⟨?_,hh⟩
    rw [Character.distribution_eq_of_equivariant (μ w) (π i w) (hπ i w) (ρ w)
      (ht w).2.2.2.2.2.choose ei.toLinearEquiv (fun g v => LinearMap.congr_fun (ei.isIntertwining' g) v)]
    exact pw.1
  have hwfin : C.HasFiniteEllipticTypes w.val hδ W := by
    by_contra hbad
    have hzero := hkill (X i).val ⟨(X i).property,hex,hbad,hcancel⟩
    rw [kpIsotypicCharacter_eq (μ b) (hπ i b) (hmod i b).1 (hmod i b).2] at hzero
    exact hib hzero
  obtain ⟨f,hf,hfi,hkill'⟩ := hwfin.avoiding C w.val hδ e S huΩ
    (fun Y hY => ⟨hY.2.1.2.1,(hY.2.1.2.2.2 w.val (by simp)).1⟩)
    (R w) (ρ w) (τ w) (ht w) hw (μ w)
  have hfi' : Character.distribution (μ w) (π i w) (hπ i w) f ≠ 0 := by
    rw [Character.distribution_eq_of_equivariant (μ w) (π i w) (hπ i w) (ρ w)
      (ht w).2.2.2.2.2.choose ei.toLinearEquiv (fun g v => LinearMap.congr_fun (ei.isIntertwining' g) v)]
    exact hfi
  obtain ⟨m,hm,J,φ,hφ,_,hs⟩ := hh
  apply neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hfi')
  apply (hs f hf).unique
  refine hasSum_zero.congr_fun fun j => ?_
  obtain ⟨Y,hY,hχ⟩ := hφ j
  rw [← hχ]
  exact hkill' Y hY

end KPTraceCoverData
end Langlands.KazhdanPatterson
