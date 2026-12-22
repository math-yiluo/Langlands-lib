import Langlands.Covering.KazhdanPatterson.KPFixedCentreThreeTypes
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerLift

/-! # Type comparisons with arbitrary detecting periodic tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open Classification (HasScalarCharacter)
open scoped Classical
attribute [local instance] trivialCoefficientAction
section Local
open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open Classification (HasScalarCharacter)
variable {F : Type} [Field F] {n r : ℕ}
local notation "G" => GeneralLinear r F

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) (c : ℤ)
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
local notation "κ" => steinbergKPCocycle hc ψ n hn hA H 0
local notation "T" => CentralTwoCocycle.pointwiseMul κ (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (T)
local notation "Z" => Subgroup.center E
variable (D : LocalSplitData (projection
    (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c)))) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ
    (NormalizedTwoCocycle.Extension (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c))) V)
  (π : Representation ℂ (GeneralLinear r F) W) (Ω : Subgroup.center
    (NormalizedTwoCocycle.Extension (CentralTwoCocycle.pointwiseMul (steinbergKPCocycle hc ψ n hn hA H 0) (determinantTwist H c))) →* ℂˣ)
  (hl : IsKPCharacterLiftWithCentre hn (steinbergKPCocycle hc ψ n hn hA H 0) H c D ε Ω ρ π) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)

include hH hr hψ hl hu
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- A discrete series witness guarantees a periodic test which detects
the target on the covering side. -/
theorem IsKPCharacterLiftWithCentre.exists_periodTest [Fintype (rootsOfUnity n F)]
    (hsq : IsEssentiallySquareIntegrable π) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace E := borel _
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] (m : Measure Fˣ) [m.IsHaarMeasure]
      (ν : Measure E) [ν.IsHaarMeasure],
    ∃ y : SchwartzBruhat E, IsKPEllipticPeriodTest T y ∧
      Character.distribution ν ρ hl.2.2.2.2.choose y ≠ 0 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro _ _ m _ ν hν
  have ha : IsAdmissible ρ := hl.2.2.2.2.choose
  obtain ⟨_,_,_,_,hall⟩ := exists_kpEllipticIndicatorPair hζ hn hA H hH hr c hc ψ hψ D m ν ε
  obtain ⟨_,f,_,hf,_,_,he,hh⟩ := hall Ω hu (I := Unit) (fun _ => ρ) (fun _ => π)
    (fun _ => ha) (fun _ => hsq.isAdmissible) (fun _ => hl) (fun _ => hsq) () Set.univ
    ⟨{()},fun _ _ => ⟨(),Finset.mem_singleton_self _,⟨Representation.Equiv.refl _⟩⟩⟩
  have hne : Character.distribution ν ρ ha f ≠ 0 := by
    refine (he ()).trans_ne (mul_ne_zero (kpTraceTransferFactor_ne_zero (F := F) (n := n) r c)
      ((hh () (Set.mem_univ _)).trans_ne ?_))
    rw [ite_eq_left ⟨Representation.Equiv.refl _⟩]
    exact one_ne_zero
  have hstar := hasKPEllipticStarValue_of_trace hζ hn hA H hH hr c hc ψ hψ D ν ε ρ ha
    hl.2.1 hl.2.2.1 f hf hne
  obtain ⟨L,hL,g,w,l,hper,hg⟩ := exists_kpEllipticPeriod_of_star hr hn κ H c D ν ρ ha hstar
  exact ⟨_,⟨L,hL,g,w,l,hper,rfl⟩,hg⟩

end Local

/-- The periodic comparison holds for every detecting periodic coset,
and at least one such coset exists. -/
def HasKPPeriodicComparison {F : Type} [Field F] {n r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [MeasurableSpace σ.Extension]
    (μ : Measure σ.Extension) [μ.IsHaarMeasure] [BorelSpace σ.Extension]
    [T2Space σ.Extension] [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V) (hρ : IsAdmissible ρ)
    (P : SchwartzBruhat σ.Extension → Prop) : Prop :=
  (∃ y, IsKPEllipticPeriodTest σ y ∧ Character.distribution μ ρ hρ y ≠ 0) ∧
  ∀ y, IsKPEllipticPeriodTest σ y → Character.distribution μ ρ hρ y ≠ 0 → P y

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

open JacquetLanglands BaseChange
/-- On an actual family with a fixed scalar comparison, obtain the type
comparison for every detecting periodic coset at the second place. -/
theorem periodicTypeComparison (Ω : Z →* ℂˣ)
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
    ∀ (u : Test a), Character.distribution (μL a) (τ a) (hτ a) u.f ≠ 0 →
    IsKPInverseCoefficient (ρ a) (centerAverage (p a)
      (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs a.val Ω) u.ft) →
    letI := C.topology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)} (hδ : IsKPQuotientRightInvariant D C.rationalLift δ)
      {I : Type} (X : I → Submodule ℂ (Lp ℂ 2 δ)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i) ∧ HasKPCentralAction δ hδ Ω (X i)) →
    ∀ {U : I → S₀ → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ ((E) v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i v, IsKPL2RightTranslationIsotypic δ hδ (π i v)
      (kpFinitePlaceTwistedAdelicEmbedding hζ v.val c C.hc C.ρ C.hJ C.s C.hs) (X i) ∧
      (π i v).IsIrreducible) →
    ∀ z : ℂ, z ≠ 0 →
    (∀ f : ∀ v, Test v, HasSum (fun i => z * ∏ v,
      Character.distribution (μ v) (π i v) (hπ i v) (f v).ft)
      (∏ v, Character.distribution (μL v) (τ v) (hτ v) (f v).f)) →
    HasKPPeriodicComparison ((T) b) (μ b) (ρ b) (ht b).2.2.2.2.2.choose
      (HasKPTypeComparison μ π hπ ρ (fun v => (ht v).2.2.2.2.2.choose) a b) := by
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
  intro μL hμL μ hμ _ m hmZ p hpZ hpair Test u hu hinv
  let := C.topology
  intro δ hδ I X hX U _ _ π hπ hmod z hz hcomp
  let A := fun v (t : Test v) => Character.distribution (μL v) (τ v) (hτ v) t.f
  let B := fun v (t : Test v) => t.ft
  let η := fun v : S₀ => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v.val Ω
  have hc (v : S₀) (i : I) : HasScalarCharacter (π i v) (Subgroup.center _).subtype (η v) :=
    (hX i).2.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v.val (hmod i v).1 (hmod i v).2
  have hu' (z) : ‖(η b z : ℂ)‖ = 1 := huΩ ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center
    hζ c C.hc C.ρ C.hJ C.s C.hs b.val z⟩
  refine ⟨?_,?_⟩
  · exact @IsKPCharacterLiftWithCentre.exists_periodTest ((F) b) _ n (r+1) _ _ _ _ _
      (primitiveRoots_finitePlaceCompletion_nonempty hζ b.val) (kpFinitePlace_natCast_ne_zero b.val)
      (kpFinitePlace_rootsOfUnity_pow b.val) ((H) b) (Or.inr rfl) (Nat.succ_pos r) c
      (C.hc (.inl b.val)) (kpFinitePlaceKernelCharacter hζ b.val C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ b.val C.ρ C.hcoeff)
      (R b) ((ε) b) (V b) (U₀ b) _ _ _ _ (ρ b) (τ b) (η b) (ht b).2 hu' _ hsq
      _ _ (m b) (hmZ b) (μ b) (hμ b)
  rintro Y ⟨L,hL,g,w,l,hper,he⟩ hY
  have hu' : Function.support Y ⊆ kpEllipticPowerLocus ((T) b) := by
    rw [he]
    apply kpCosetTest_support
    simpa only [pow_one] using hper.2.2 1 (Nat.coprime_one_left l)
  have hreg : Function.support Y ⊆ kpRegularPowerLocus ((T) b) := fun _ hy => ⟨(hu' hy).1.1,(hu' hy).2⟩
  have hne : b.val ≠ a.val := fun h => hab (Subtype.ext h)
  obtain ⟨y,hy,hpull⟩ := (hpair b hab).1 (b.val = a.val) (b.val = b.val) hne Y hreg (fun _ => hu')
  have hlin : A b y ≠ 0 := by
    have := LocalFieldTopology.generalLinear_secondCountableTopology ((F) b) (r+1)
    obtain ⟨α,hα,ht'⟩ := kpTrace_of_characterLift (kpFinitePlace_natCast_ne_zero b.val)
      ((κ) b) ((H) b) c ((ε) b) (R b) (μ b)
    have htrace := ht' (ρ b) (τ b) (hρ b) (hτ b) (ht b).2.2 Y (fun _ hy => hreg hy) y.f hpull
    have hnz := right_ne_zero_of_mul (htrace.symm.trans_ne hY)
    intro hzero
    apply hnz
    have hscale : α = Measure.haarScalarFactor α (μL b) • (μL b) := Measure.isMulLeftInvariant_eq_smul _ _
    calc
      _ = (Measure.haarScalarFactor α (μL b) : ℂ) * A b y := by
        unfold A
        rw [← distribution_smul_measure (μL b) (τ b) (hτ b)]
        congr 2
      _ = 0 := by rw [hzero, mul_zero]
  refine ⟨hY,Test,A,B,u,y,z,hy,hz,hu,hlin,?_,?_,?_,hcomp⟩
  · let θ := fun (v : S₀) (f : SchwartzBruhat ((E) v)) (i : I) =>
      Character.distribution (μ v) (π i v) (hπ i v) f
    let Φ := fun (v : S₀) (f : Test v) => θ v f.ft
    have ha : HasKPTraceGap (Φ a u) := HasKPTraceGap.of_inverseCoefficient (μ a) (p a)
      (hρ a) (ht a).2.2.1 hinv (fun i : I => π i a) (fun i => hπ i a) (fun i => (hmod i a).2) (hc a)
    have hb : HasKPWeightedFiniteness (Φ b) (fun i => θ b Y i ≠ 0) := by
      rw [he]
      exact (hpair b hab).weightedFiniteness (μ b) (fun i : I => π i b) (fun i => hπ i b)
        hne hL hper (η b) (hc b)
    intro s
    let R := fun v i => ∃ f ∈ s v, θ v f i ≠ 0
    let Q := fun v i => (v = a → Φ a u i ≠ 0) ∧ (v = b → θ b Y i ≠ 0) ∧ (v ≠ a → v ≠ b → R v i)
    have hfin : {i | ∀ v, Q v i}.Finite := by
      refine HasKPWeightedFiniteness.product Φ Q y ?_ ?_ hz (fun f => (hcomp f).summable)
      · intro t ht hs
        exact (hb t ht hs).subset (fun i h => ⟨h.1,h.2.2.1 rfl⟩)
      · intro v hvb
        by_cases hva : v = a
        · subst v; exact ⟨u,ha,fun i h => h.1 rfl⟩
        have hmaj : HasKPTraceMajorant (Φ v) (R v) := (hpair v hva).majorant (μ v)
          (fun i : I => π i v) (fun i => hπ i v) (fun he => hva (Subtype.ext he))
          (fun he => hvb (Subtype.ext he)) (s v)
        obtain ⟨f,hg,hf⟩ := hmaj
        exact ⟨f,hg,fun i h => hf i (h.2.2 hva hvb)⟩
    exact hfin.subset (fun i h v => ⟨fun _ => h.1,fun _ => h.2.1,h.2.2 v⟩)
  · intro i hi
    obtain ⟨e'⟩ := hinv.equiv_of_trace (μ a) (p a) (ht a).2.2.1 (hmod i a).2 (hπ i a) (hc a i) hi
    exact ⟨e'.symm⟩
  · intro v hva hvb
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
      I (fun i : I => U i v) _ _ (fun i : I => π i v) (fun i => hπ i v)
      (fun i => (hmod i v).2) (fun i =>
        (kpTraceIsotypic C v.val (hX i).1 _ (hmod i v).1 (hmod i v).2).2) (hc v)

end KPTraceCoverData
end Langlands.KazhdanPatterson
