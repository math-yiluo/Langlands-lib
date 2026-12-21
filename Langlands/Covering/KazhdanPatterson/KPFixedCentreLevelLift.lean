import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevelExtraction
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorTests

/-! # Lifting away from one place by fixed-level selection -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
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

/-- A member of the specified family lifting at every finite place except
possibly one, with a nonzero elliptic star value at that place. -/
def HasLiftOffPlace (Ω : Z →* ℂˣ)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (S : CuspidalOperatorRealization K r) (b : Global.FinitePlace K) :
    letI := C.topology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)} (_ : IsKPQuotientRightInvariant D C.rationalLift δ),
      Set (Submodule ℂ (Lp ℂ 2 δ)) → Prop := by
  let := C.topology
  intro δ hδ 𝓑
  exact ∃ X ∈ 𝓑, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val X ∧
    HasKPCentralAction δ hδ Ω X ∧ C.LiftsOutside e S hδ {b} X ∧ C.HasEllipticStarComponent b Ω hδ X

/-- A comparison of integral multiplicities suffices with a selecting pair at
`a`, a detecting periodic pair at `b`, and determinant power transfer at the
remaining selected places. -/
theorem HasIntegralSectorComparison.levelLift (Ω : Z →* ℂˣ)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (S : CuspidalOperatorRealization K r) (a b : S₀) (hab : b ≠ a)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (hτ : ∀ v, IsAdmissible (τ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S (R v) Ω (ρ v) (τ v))
    (hm : ∀ v : S₀, v ≠ a → v ≠ b → HasKPDetPowerTransfer (kpFinitePlace_natCast_ne_zero v.val)
      ((κ) v) ((H) v) c (R v) ((ε) v))
    (ω : ∀ v, ((F) v)ˣ →* ℂˣ) (ho : ∀ v, IsOpen ((ω v).ker : Set ((F) v)ˣ)) :
    letI : ∀ v : S₀, TopologicalSpace ((E) v) := fun v => (R v).topology
    letI : ∀ v : S₀, MeasurableSpace ((E) v) := fun _ => borel _
    haveI : ∀ v : S₀, IsTopologicalGroup ((E) v) := fun v => (R v).isTopologicalGroup
    haveI : ∀ v : S₀, T2Space ((E) v) := fun v => (R v).t2Space
    haveI : ∀ v : S₀, LocallyCompactSpace ((E) v) := fun v => (R v).locallyCompactSpace
    haveI : ∀ v : S₀, TotallyDisconnectedSpace ((E) v) := fun v => (R v).totallyDisconnectedSpace
    haveI : ∀ v : S₀, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
    ∀ (μL : ∀ v, Measure ((G) v)) [∀ v, (μL v).IsHaarMeasure]
    (μ : ∀ v, Measure ((E) v)) [∀ v, (μ v).IsHaarMeasure] [(μ a).IsMulRightInvariant]
    (m : ∀ v, Measure ((F) v)ˣ) [∀ v, (m v).IsHaarMeasure]
    (p : ∀ v, Measure (Subgroup.center ((E) v))) [∀ v, (p v).IsHaarMeasure],
    (∀ v, v ≠ a → HasKPPowerComparisonTests (kpFinitePlace_natCast_ne_zero v.val)
      ((κ) v) ((H) v) c ((ε) v) (m v) (p v) (ω v)) →
    let Test := fun v : S₀ => KPComparisonPair (kpFinitePlace_natCast_ne_zero v.val)
      ((κ) v) ((H) v) c ((ε) v) (m v) (p v) (ω v) (v.val = a.val) (v.val = b.val)
    ∀ (u : Test a) (y : Test b), Character.distribution (μL a) (τ a) (hτ a) u.f ≠ 0 →
    Character.distribution (μL b) (τ b) (hτ b) y.f ≠ 0 →
    IsKPInverseCoefficient (ρ a) (centerAverage (p a)
      (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs a.val Ω) u.ft) →
    ∀ {L : OpenSubgroup ((E) b)} (hL : IsCompact (L : Set ((E) b))) {g : (E) b}
      {w : Subgroup.center ((E) b)} {l : ℕ}, IsKPEllipticPeriod ((T) b) L g w l →
    y.ft = TestFunction.leftTranslate g (TestFunction.subgroupIndicator L hL) →
    letI := C.topology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)} (hδ : IsKPQuotientRightInvariant D C.rationalLift δ)
      (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))),
    C.HasIntegralSectorComparison Ω e S a.val b.val τ hτ ω μL μ m p hδ 𝓑 →
    C.HasLiftOffPlace Ω e S b.val hδ 𝓑 := by
  let : ∀ v : S₀, TopologicalSpace ((E) v) := fun v => (R v).topology
  let : ∀ v : S₀, MeasurableSpace ((E) v) := fun _ => borel _
  have : ∀ v : S₀, IsTopologicalGroup ((E) v) := fun v => (R v).isTopologicalGroup
  have : ∀ v : S₀, T2Space ((E) v) := fun v => (R v).t2Space
  have : ∀ v : S₀, LocallyCompactSpace ((E) v) := fun v => (R v).locallyCompactSpace
  have : ∀ v : S₀, TotallyDisconnectedSpace ((E) v) := fun v => (R v).totallyDisconnectedSpace
  have : ∀ v : S₀, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
  have : ∀ v : S₀, SecondCountableTopology ((E) v) := fun v => by
    have := LocalFieldTopology.generalLinear_secondCountableTopology ((F) v) (r+1)
    exact localSplit_secondCountableTopology ((T) v) (R v)
  have hρ (v : S₀) : IsAdmissible (ρ v) := (ht v).2.2.2.2.2.choose
  intro μL hμL μ hμ _ m hmZ p hpZ hpair Test u y hu hy hinv L hL g w l hper he
  let := C.topology
  intro δ hδ 𝓑 h
  obtain ⟨J,X,d,z,_,hX,U,_,_,π,hπ,hmod,hcomp,hfin⟩ := h.finiteTestLists C Ω e S a b hab τ hτ ω
    μL μ m p hpair u (ρ a) (hρ a) (ht a).2.2.1 hinv hL hper hδ 𝓑
  rw [← he] at hfin
  let I := Σ j, Fin (d j)
  let A := fun v (t : Test v) => Character.distribution (μL v) (τ v) (hτ v) t.f
  let B := fun v (t : Test v) => t.ft
  let P := fun v (i : I) => Nonempty ((π i.1 v).Equiv (ρ v))
  let η := fun v : S₀ => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v.val Ω
  have hc (v : S₀) (i : I) : HasScalarCharacter (π i.1 v) (Subgroup.center _).subtype (η v) :=
    (hX i.1).2.1.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v.val (hmod i.1 v).1 (hmod i.1 v).2
  have hsel (v : S₀) (hva : v ≠ a) (hvb : v ≠ b) : HasKPLevelSelector
      (fun f (i : I) => Character.distribution (μ v) (π i.1 v) (hπ i.1 v) f) (A v)
      (fun t i => Character.distribution (μ v) (π i.1 v) (hπ i.1 v) (B v t)) (P v) := by
    refine HasKPTraceRealization.levelSelector (μ v) (ρ v) (hρ v) (ht v).2.2.1
      (fun i : I => π i.1 v) (fun i => hπ i.1 v) (fun i => (hmod i.1 v).2) ?_
    have hd (x y : Fin (r+1) → ((F) v)ˣ) :
        ((T) v) (diagonalUnits x, diagonalUnits y) = torusPairing ((H) v) c x y := by
      rw [kpFinitePlaceTwistedCocycle_apply]
      exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v.val x y
    exact @HasKPDetPowerTransfer.freeTrace ((F) v) _ _ _ _ _ n (r+1) _
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v.val) (kpFinitePlace_natCast_ne_zero v.val)
      (kpFinitePlace_rootsOfUnity_pow v.val) ((H) v) (Or.inr rfl) (Nat.succ_pos r) c
      (C.hc (.inl v.val)) (kpFinitePlaceKernelCharacter hζ v.val C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v.val C.ρ C.hcoeff) _
      hd (R v) ((ε) v) (μ v) (hμ v) (μL v) (hμL v) _ _ (m v) (hmZ v) (p v) (hpZ v)
      (ω v) (η v) (v.val = a.val) (v.val = b.val) (ho v)
      (fun e => hva (Subtype.ext e)) (fun e => hvb (Subtype.ext e)) (hm v hva hvb)
      (V v) (U₀ v) _ _ _ _ (ρ v) (τ v) (hρ v) (hτ v) (ht v).2.2 (ht v).2.1
      I (fun i : I => U i.1 v) _ _ (fun i : I => π i.1 v) (fun i => hπ i.1 v)
      (fun i => (hmod i.1 v).2) (fun i =>
        (kpTraceIsotypic C v.val (hX i.1).1 _ (hmod i.1 v).1 (hmod i.1 v).2).2) (hc v)
  obtain ⟨i,_,hi,hb,hfree⟩ := hfin.extract A B P u y hab hu hy hsel (fun _ => z) hcomp
  obtain ⟨hx,hz,hout⟩ := hX i.1
  refine ⟨(X i.1).val,(X i.1).property,hx,hz,?_,?_⟩
  · rintro ⟨v,hv⟩
    by_cases hmem : v ∈ S₀
    · let t : S₀ := ⟨v,hmem⟩
      apply (C.globalLift_iff_target_equiv v e S (R t) Ω (ρ t) (τ t) (ht t) (π i.1 t)
        hz (hπ i.1 t) (hmod i.1 t).2 (hmod i.1 t).1).mpr
      by_cases hta : t = a
      · change P t i
        rw [hta]
        obtain ⟨e'⟩ := hinv.equiv_of_trace (μ a) (p a) (ht a).2.2.1 (hmod i.1 a).2 (hπ i.1 a) (hc a i) hi
        exact ⟨e'.symm⟩
      exact hfree t hta (fun heq => hv (Finset.mem_singleton.mpr (congrArg Subtype.val heq)))
    · exact hout ⟨v,hmem⟩
  obtain ⟨hu',hg'⟩ := kpTraceIsotypic C b.val hx _ (hmod i.1 b).1 (hmod i.1 b).2
  refine ⟨R b,U i.1 b,_,_,π i.1 b,⟨hπ i.1 b,(hmod i.1 b).2,(hmod i.1 b).1,hu',hc b i,hg'⟩,?_⟩
  have hs : Function.support y.ft ⊆ kpEllipticPowerLocus ((T) b) := by
    rw [he]
    apply kpCosetTest_support
    simpa only [pow_one] using hper.2.2 1 (Nat.coprime_one_left l)
  exact @hasKPEllipticStarValue_of_trace ((F) b) _ _ _ _ _ (r+1) n _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ b.val)
    (kpFinitePlace_natCast_ne_zero b.val) (kpFinitePlace_rootsOfUnity_pow b.val)
    ((H) b) (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl b.val)) (kpFinitePlaceKernelCharacter hζ b.val C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ b.val C.ρ C.hcoeff)
    (R b) (μ b) (hμ b) ((ε) b) (U i.1 b) _ _ (π i.1 b) (hπ i.1 b) (hmod i.1 b).2 hg' y.ft hs hb

end KPTraceCoverData
end Langlands.KazhdanPatterson
