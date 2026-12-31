import Langlands.Covering.KazhdanPatterson.KPFixedCentreCommonElliptic
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveSector
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveCoefficient
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveFibre

/-! # Positive fibre comparisons on detecting elliptic tests -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16500000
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

/-- Keep the positive local factors at the two auxiliary places and at
every free place when passing to a comparison in the target fibre. -/
theorem positiveEllipticTypeComparison (Ω : Z →* ℂˣ)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (S : CuspidalOperatorRealization K r) (a b : S₀) (hab : b ≠ a)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (hτ : ∀ v, IsAdmissible (τ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S (R v) Ω (ρ v) (τ v))
    (hsq : IsEssentiallySquareIntegrable (τ b)) (huΩ : ∀ z, ‖(Ω z : ℂ)‖ = 1)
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
    ∀ (u : Test a), IsKPPositiveWeight (Character.distribution (μL a) (τ a) (hτ a) u.f) →
    IsKPPositiveSelectingTest (μ a) (p a)
      (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs a.val Ω)
      (ρ a) (ht a).2.2.2.2.2.choose u.ft →
    letI := C.topology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)} (hδ : IsKPQuotientRightInvariant D C.rationalLift δ)
      {I : Type} (X : I → Submodule ℂ (Lp ℂ 2 δ)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i) ∧ HasKPCentralAction δ hδ Ω (X i)) →
    ∀ {U : I → S₀ → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ ((E) v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i v, IsKPL2RightTranslationIsotypic δ hδ (π i v)
      (kpFinitePlaceTwistedAdelicEmbedding hζ v.val c C.hc C.ρ C.hJ C.s C.hs) (X i) ∧
      (π i v).IsIrreducible) →
    ∀ z : ℂ, IsKPPositiveWeight z →
    (∀ f : ∀ v, Test v, HasSum (fun i => z * ∏ v,
      Character.distribution (μ v) (π i v) (hπ i v) (f v).ft)
      (∏ v, Character.distribution (μL v) (τ v) (hτ v) (f v).f)) →
    HasKPEllipticComparison ((T) b) (μ b) (ρ b) (ht b).2.2.2.2.2.choose
      (HasKPPositiveFibre μ π hπ ρ (fun v => (ht v).2.2.2.2.2.choose) a b) := by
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
  intro μL hμL μ hμ _ m hmZ p hpZ hpair Test u hu htest
  let := C.topology
  intro δ hδ I X hX U _ _ π hπ hmod z hz hcomp
  let A := fun v (t : Test v) => Character.distribution (μL v) (τ v) (hτ v) t.f
  let B := fun v (t : Test v) => t.ft
  let η := fun v : S₀ => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v.val Ω
  have hc (v : S₀) (i : I) : HasScalarCharacter (π i v) (Subgroup.center _).subtype (η v) :=
    (hX i).2.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v.val (hmod i v).1 (hmod i v).2
  have hinv := htest.2
  obtain ⟨hd,hcmp⟩ := C.ellipticTypeComparison Ω e S a b hab τ hτ R ρ ht hsq huΩ hm ω ho
    μL μ m p hpair u hu.ne_zero hinv hδ X hX π hπ hmod z hz.ne_zero hcomp
  refine ⟨hd,?_⟩
  intro Y hsup hY
  have hreg : Function.support Y ⊆ kpRegularPowerLocus ((T) b) := fun _ hy => ⟨(hsup hy).1.1,(hsup hy).2⟩
  have hne : b.val ≠ a.val := fun h => hab (Subtype.ext h)
  obtain ⟨y,hy,hpull⟩ := (hpair b hab).1 (b.val = a.val) (b.val = b.val) hne Y hreg (fun _ => hsup)
  have hstar : IsKPPositiveScale (Character.distribution (μ b) (ρ b) (hρ b) Y) (A b y) :=
    kpPositiveTrace_of_characterLift (kpFinitePlace_natCast_ne_zero b.val)
      ((κ) b) ((H) b) c ((ε) b) (R b) (μ b) (μL b) (ρ b) (τ b)
      (hρ b) (hτ b) (ht b).2.2 Y (fun _ hy => hreg hy) y.f hpull
  refine (hcmp Y hsup hY).positiveFibre (fun i v => (hmod i v).2) (fun v => (ht v).2.2.1)
    hab A B u y hy htest.1.ne_zero ?_ (htest.1.scale hu) hstar ?_ hz hcomp
  · intro i hi
    obtain ⟨e'⟩ := hinv.equiv_of_trace (μ a) (p a) (ht a).2.2.1 (hmod i a).2 (hπ i a) (hc a i) hi
    exact ⟨e'.symm⟩
  · intro v hva hvb
    have hd (x y : Fin (r+1) → ((F) v)ˣ) :
        ((T) v) (diagonalUnits x, diagonalUnits y) = torusPairing ((H) v) c x y := by
      rw [kpFinitePlaceTwistedCocycle_apply]
      exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v.val x y
    exact @HasKPDetPowerTransfer.positiveFreeTrace ((F) v) _ _ _ _ _ n (r+1) _
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v.val) (kpFinitePlace_natCast_ne_zero v.val)
      (kpFinitePlace_rootsOfUnity_pow v.val) ((H) v) (Or.inr rfl) (Nat.succ_pos r) c
      (C.hc (.inl v.val)) (kpFinitePlaceKernelCharacter hζ v.val C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v.val C.ρ C.hcoeff) _
      hd (R v) ((ε) v) (μ v) (hμ v) (μL v) (hμL v) _ _ (m v) (hmZ v) (p v) (hpZ v)
      (ω v) (η v) (v.val = a.val) (v.val = b.val) (ho v)
      (fun e => hva (Subtype.ext e)) (fun e => hvb (Subtype.ext e)) (hm v hva hvb)
      (V v) (U₀ v) _ _ _ _ (ρ v) (τ v) (hρ v) (hτ v) (ht v).2.2 (ht v).2.1
      I (fun i : I => U i v) _ _ (fun i : I => π i v) (fun i => hπ i v)
      (fun i => (hmod i v).2) (fun i =>
        (kpTraceIsotypic C v.val (hX i).1 _ (hmod i v).1 (hmod i v).2).2) (hc v)

/-- One family of local models with repetitions works for each eligible
second auxiliary place and gives a positive ratio in the corresponding
target fibre on every detecting elliptic test. -/
def HasPositiveEllipticComparisons (Ω : Z →* ℂˣ)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (S : CuspidalOperatorRealization K r) (a : S₀)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S (R v) Ω (ρ v) (τ v))
    : letI := C.topology
      ∀ {δ : Measure (KPAutomorphicQuotient D σ)} (_ : IsKPQuotientRightInvariant D σ δ),
        Set (Submodule ℂ (Lp ℂ 2 δ)) → Prop := by
  let := C.topology
  intro δ hδ 𝓑
  let : ∀ v : S₀, TopologicalSpace ((E) v) := fun v => (R v).topology
  let : ∀ v : S₀, MeasurableSpace ((E) v) := fun _ => borel _
  have : ∀ v : S₀, IsTopologicalGroup ((E) v) := fun v => (R v).isTopologicalGroup
  have : ∀ v : S₀, T2Space ((E) v) := fun v => (R v).t2Space
  have : ∀ v : S₀, LocallyCompactSpace ((E) v) := fun v => (R v).locallyCompactSpace
  have : ∀ v : S₀, TotallyDisconnectedSpace ((E) v) := fun v => (R v).totallyDisconnectedSpace
  have : ∀ v : S₀, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
  exact ∃ (μ : ∀ v, Measure ((E) v)) (_ : ∀ v, (μ v).IsHaarMeasure)
    (I : Type) (X : I → 𝓑) (U : I → S₀ → Type) (_ : ∀ i v, AddCommGroup (U i v))
    (_ : ∀ i v, Module ℂ (U i v)) (π : ∀ i v, Representation ℂ ((E) v) (U i v))
    (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i).val ∧
      HasKPCentralAction δ hδ Ω (X i).val ∧ C.LiftsOutside e S hδ S₀ (X i).val) ∧
    (∀ i v, IsKPL2RightTranslationIsotypic δ hδ (π i v)
      (kpFinitePlaceTwistedAdelicEmbedding hζ v.val c C.hc C.ρ C.hJ C.s C.hs) (X i).val ∧
      (π i v).IsIrreducible) ∧
    ∀ b : S₀, b ≠ a → IsEssentiallySquareIntegrable (τ b) → C.HasFreePlaceTransfer R a b →
      HasKPEllipticComparison ((T) b) (μ b) (ρ b) (ht b).2.2.2.2.2.choose
        (HasKPPositiveFibre μ π hπ ρ (fun v => (ht v).2.2.2.2.2.choose) a b)

/-- Choose the common multiplicities before selecting either the second
place or the detecting test there. -/
theorem positiveEllipticComparisons (hr : 0 < r)
    (S : KPLinearIndex K r) (hpw : C.HasMatchedSourcePowers S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    (hχ : S.val.HasCentralCharacter χ)
    (hΩ : letI := C.topology; IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hs : ∀ v ∉ S₀, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (hn : ∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1)
    (a : S₀)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (u : K), e v (algebraMap K (FiniteCompletion K v) u) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion u)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v))
    (R : ∀ v : S₀, LocalSplitData (projection ((T) v)))
    {V : S₀ → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ ((E) v) (V v))
    (ht : ∀ v : S₀, C.IsFixedCentreTarget v.val e S.val (R v) Ω (ρ v) (τ v))
    (hsc : GeneralLinear.IsSupercuspidal (τ a)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → IsFiniteMeasure δ →
    ∀ (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))),
    (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) →
    𝓑.Pairwise (fun X Y => X ⟂ Y) → (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) →
    C.HasPositiveEllipticComparisons Ω e S.val a τ R ρ ht hδ 𝓑 := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro δ hδ hδn hfin 𝓑 hi horth hspan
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
  have hτ (v) : IsAdmissible (τ v) := (ht v).2.2.2.2.2.choose_spec.choose
  have hir (v) : (τ v).IsIrreducible := (ht v).2.2.2.2.1
  choose ω hω using fun v => exists_hasScalarCharacter_generalLinear (τ v) (hτ v) (hir v)
  have ho (v) : IsOpen ((ω v).ker : Set ((F) v)ˣ) := by
    have := nontrivial_of_isIrreducible (hir v)
    exact (hω v).isOpen_ker GeneralLinear.scalarContinuous.continuous (hτ v).1
  have hcomp : TraceComponents S e τ ω := fun v => ⟨hir v,(ht v).1,hω v⟩
  let η := fun v : S₀ => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v.val Ω
  have hu (v) (z) : ‖(η v z : ℂ)‖ = 1 := hΩ.2.2.1 ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center
    hζ c C.hc C.ρ C.hJ C.s C.hs v.val z⟩
  have hp (x : ((F) a)ˣ) (hx) : η a ⟨scalarPowerLift ((T) a) n x,hx⟩ = ω a x :=
    (hΩ.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs a.val x hx).trans
      ((ht a).1.scalar_eq_place a.val hχ (hω a) (he a.val).2 (heK a.val) x).symm
  have hd (v : S₀) (x y : Fin (r+1) → ((F) v)ˣ) :
      ((T) v) (diagonalUnits x, diagonalUnits y) = torusPairing ((H) v) c x y := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v.val x y
  have : ∀ v : S₀, LocallyCompactSpace ((F) v)ˣ := fun v => LocalFieldTopology.units_locallyCompactSpace _
  let μL : ∀ v : S₀, Measure ((G) v) := fun _ => Measure.haar
  let μ : ∀ v : S₀, Measure ((E) v) := fun _ => Measure.haar
  let m : ∀ v : S₀, Measure ((F) v)ˣ := fun _ => Measure.haar
  have hμL : ∀ v, (μL v).IsHaarMeasure := fun v => by unfold μL; infer_instance
  have hμ : ∀ v, (μ v).IsHaarMeasure := fun v => by unfold μ; infer_instance
  have hmZ : ∀ v, (m v).IsHaarMeasure := fun v => by unfold m; infer_instance
  have : (μ a).IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter ((T) a) (R a) (kpFinitePlace_natCast_ne_zero a.val)) (μ a)
  have pairs (v : S₀) : ∃ p : Measure (Subgroup.center ((E) v)), p.IsHaarMeasure ∧
      HasKPPowerComparisonTests (kpFinitePlace_natCast_ne_zero v.val) ((κ) v) ((H) v) c ((ε) v)
        (m v) p (ω v) := by
    obtain ⟨p,hp',htest⟩ := exists_kpPowerComparisonTests (kpFinitePlace_natCast_ne_zero v.val)
      ((κ) v) ((H) v) c (Nat.succ_pos r) (primitiveRoots_finitePlaceCompletion_nonempty hζ v.val)
      (Or.inr rfl) (hd v) (R v) (m v)
    exact ⟨p,hp',htest ((ε) v) (ω v) (ho v)⟩
  choose p hpZ hpair using pairs
  have htop (v : S₀) : IsHomeomorph (C.traceLocalEquiv v.val).symm := C.isHomeomorph_twisted v.val (R v)
  obtain ⟨J,X,d,z,hz,hX,U,gU,mU,π,hπ,hmod,hsum⟩ := C.positiveSectorComparison hr S hpw hχ hΩ hs hn
    e he heK τ hτ ω hcomp μL μ m p hδ hδn hfin htop 𝓑 hi horth hspan
  let I := Σ j, Fin (d j)
  refine ⟨μ,hμ,I,fun i => X i.1,fun i => U i.1,fun i => gU i.1,fun i => mU i.1,
    fun i => π i.1,fun i => hπ i.1,fun i => hX i.1,fun i => hmod i.1,?_⟩
  intro b hab hsq hm
  have hne : b.val ≠ a.val := fun h => hab (Subtype.ext h)
  obtain ⟨u,hua,hinv⟩ := @IsKPCharacterLiftWithCentre.positiveSelectingComparison ((F) a) _ n (r+1) _ _ _ _ _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ a.val) (kpFinitePlace_natCast_ne_zero a.val)
    (kpFinitePlace_rootsOfUnity_pow a.val) ((H) a) (Or.inr rfl) (Nat.succ_pos r) c
    (C.hc (.inl a.val)) (kpFinitePlaceKernelCharacter hζ a.val C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ a.val C.ρ C.hcoeff)
    (R a) ((ε) a) (V a) (U₀ a) _ _ _ _ (ρ a) (τ a) (η a) (ht a).2 (hu a) (hd a) (ω a) (hω a) (ho a)
    (hΩ.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs a.val C.ε.property) hp hsc
    _ _ (m a) (hmZ a) (p a) (hpZ a) (μL a) (hμL a) (μ a) (hμ a) (a.val = a.val) (a.val = b.val) (Ne.symm hne)
  exact C.positiveEllipticTypeComparison Ω e S.val a b hab τ hτ R ρ ht hsq hΩ.2.2.1 hm ω ho μL μ m p
    (fun v _ => hpair v) u hua hinv hδ (fun i : I => (X i.1).val)
    (fun i => ⟨(hX i.1).1,(hX i.1).2.1⟩) (fun i => π i.1) (fun i => hπ i.1)
    (fun i => hmod i.1) z hz (hsum a b hab.symm)

end KPTraceCoverData
end Langlands.KazhdanPatterson
