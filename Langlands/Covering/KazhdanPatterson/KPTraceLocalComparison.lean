import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.Covering.KazhdanPatterson.KPTraceCoverMeasure
import Langlands.Covering.KazhdanPatterson.KPTraceIsotypic
import Langlands.Covering.KazhdanPatterson.KPTraceSlice
import Langlands.Covering.KazhdanPatterson.KPCompletionWithRoots

/-! # Localizing the trace comparison at a finite place -/

noncomputable section

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic Langlands.HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Pairs of matching functions with the extra local conditions at the two auxiliary places.
The propositions `P` and `Q` designate the first and second auxiliary place. -/
structure KPComparisonPair {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    [MeasurableSpace (GeneralLinear r F)] [MeasurableSpace Fˣ]
    [TopologicalSpace (K.pointwiseMul (determinantTwist H c)).Extension]
    [MeasurableSpace (K.pointwiseMul (determinantTwist H c)).Extension]
    (μZ : Measure Fˣ)
    (μZt : Measure (Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension))
    (ω : Fˣ →* ℂˣ) (P Q : Prop) where
  f : SchwartzBruhat (GeneralLinear r F)
  ft : SchwartzBruhat (K.pointwiseMul (determinantTwist H c)).Extension
  matching : AreKPCentralAverageMatching hn K H c ε μZ μZt ω f ft
  supercusp : P → IsGLSupercuspForm f ∧
    IsCoverSupercuspForm (K.pointwiseMul (determinantTwist H c)) ft
  elliptic : P ∨ Q → HasVanishingNonEllipticOrbitalIntegrals f ∧
    HasVanishingNonEllipticCoverOrbitalIntegrals (K.pointwiseMul (determinantTwist H c)) ft
  regular : Q → (∀ g, ¬ IsRegularSemisimple g → f g = 0) ∧
    ∀ g, ¬ IsRegularSemisimple (projection (K.pointwiseMul (determinantTwist H c)) g) → ft g = 0

private theorem comparison_completion {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (finitePlaceCompletionRingEquiv v).symm (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x := by
  rw [RingEquiv.symm_apply_eq]
  exact (finitePlaceCompletionRingEquiv_toCompletion v x).symm

set_option maxHeartbeats 1500000 in
/-- With nonvanishing tests and the indicated cuspidal data, the trace comparison gives a
weighted local identity for genuine unitarizable irreducible representations of the cover. -/
def KPTraceLocalComparisonStatement : Prop :=
  KPTraceComparisonStatement →
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ) (C : KPTraceCoverData hζ (r' + 1) c),
  ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
  ∀ (V : Finset (HeightOneSpectrum (𝓞 K))) (u₀ u₁ : HeightOneSpectrum (𝓞 K)),
    u₀ ∈ V → u₁ ∈ V → u₀ ≠ u₁ →
    (∀ v ∉ V, HeightOneSpectrum.adicAbv K v (n : K) = 1) →
    (∀ v ∉ V, ∃ φ : S.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r' + 1) v,
        S.realization.localRepresentation v k φ = φ) →
  -- The local components of `π` at the places of `V`, with their central characters.
  ∀ (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (W v))
    (hτ : ∀ v, IsAdmissible (τ v))
    (ω : ∀ v : V, (HeightOneSpectrum.adicAbv K v.1).Completionˣ →* ℂˣ),
    (∀ v, (τ v).IsIrreducible ∧
      IsCuspidalRealizationLocalComponent S v.1
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (finitePlaceCompletionRingEquiv v.1).symm.toRingHom)) ∧
      HasScalarCharacter (τ v) GeneralLinear.scalar (ω v) ∧
      ∀ ζ : rootsOfUnity n (HeightOneSpectrum.adicAbv K v.1).Completion,
        ω v (ζ : (HeightOneSpectrum.adicAbv K v.1).Completionˣ) = 1) →
  -- Borel σ-algebras on `GL_r(K_v)` and `K_vˣ`.
  letI : ∀ v : V,
      MeasurableSpace (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => borel _
  haveI : ∀ v : V,
      BorelSpace (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => ⟨rfl⟩
  letI : ∀ v : V,
      MeasurableSpace (HeightOneSpectrum.adicAbv K v.1).Completionˣ := fun _ => borel _
  haveI : ∀ v : V,
      BorelSpace (HeightOneSpectrum.adicAbv K v.1).Completionˣ := fun _ => ⟨rfl⟩
  haveI : ∀ v : V,
      TotallyDisconnectedSpace
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
  ∀ D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ)),
  letI : ∀ v : V, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).topology
  haveI : ∀ v : V, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).isTopologicalGroup
  haveI : ∀ v : V, T2Space (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).t2Space
  haveI : ∀ v : V, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).locallyCompactSpace
  haveI : ∀ v : V, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).totallyDisconnectedSpace
  letI : ∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun _ => borel _
  haveI : ∀ v : V, BorelSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun _ => ⟨rfl⟩
  -- Haar measures on the groups and on their centers.
  ∀ (μ : ∀ v : V, Measure (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion))
    [∀ v, (μ v).IsHaarMeasure]
    (μt : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension)
    [∀ v, (μt v).IsHaarMeasure]
    (μZ : ∀ v : V, Measure (HeightOneSpectrum.adicAbv K v.1).Completionˣ)
    [∀ v, (μZ v).IsHaarMeasure]
    (μZt : ∀ v : V, Measure (Subgroup.center (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension))
    [∀ v, (μZt v).IsHaarMeasure],
  let Test := fun v : V => KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
    (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μZ v) (μZt v) (ω v)
    (v.1 = u₀) (v.1 = u₁)
  ∀ (w : V), w.1 ≠ u₀ → w.1 ≠ u₁ →
  ∀ x : ∀ v, Test v, (∀ v, Character.distribution (μ v) (τ v) (hτ v) (x v).f ≠ 0) →
  ∃ (ι : Type) (Wt : ι → Type) (_ : ∀ i, AddCommGroup (Wt i)) (_ : ∀ i, Module ℂ (Wt i))
    (τt : ∀ i, Representation ℂ (kpFinitePlaceTwistedCocycle hζ w.1 c C.hc C.ρ).Extension (Wt i))
    (hτt : ∀ i, IsAdmissible (τt i)) (m : ι → ℂ),
    (∀ i, (τt i).IsIrreducible ∧ IsUnitarizable (τt i) ∧
      ∀ a z, τt i (inl _ a) z =
        ((kpFinitePlaceCoefficientCharacter hζ w.1 C.ε.val C.ε.property).val a : ℂ) • z) ∧
    (∃ i, m i ≠ 0) ∧
    ∀ (f : SchwartzBruhat (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K w.1).Completion))
      (ft : SchwartzBruhat (kpFinitePlaceTwistedCocycle hζ w.1 c C.hc C.ρ).Extension),
      AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero w.1)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w.1 0 C.hc C.ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w.1) c
        (kpFinitePlaceCoefficientCharacter hζ w.1 C.ε.val C.ε.property) (μZ w) (μZt w) (ω w) f ft →
      Summable (fun i => m i * Character.distribution (μt w) (τt i) (hτt i) ft) ∧
      Character.distribution (μ w) (τ w) (hτ w) f =
        ∑' i, m i * Character.distribution (μt w) (τt i) (hτt i) ft

set_option maxHeartbeats 2200000 in
theorem kpTraceLocalComparison : KPTraceLocalComparisonStatement := by
  classical
  intro h K _ _ _ n _ hζ r' hr c C S hsph hinf V u₀ u₁ hu₀ hu₁ hu hn hun W _ _ τ hτ ω hω
    D μ _ μt _ μZ _ μZt _ Test w hw₀ hw₁ x hx
  let := C.topology
  let := C.group
  let : ∀ v : V, MeasurableSpace (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => borel _
  let : ∀ v : V, MeasurableSpace (HeightOneSpectrum.adicAbv K v.1).Completionˣ := fun _ => borel _
  let : ∀ v : V, TotallyDisconnectedSpace
      (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
  let : ∀ v : V, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).topology
  let : ∀ v : V, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).isTopologicalGroup
  let : ∀ v : V, T2Space (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).t2Space
  let : ∀ v : V, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).locallyCompactSpace
  let : ∀ v : V, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun v => (D v).totallyDisconnectedSpace
  let : ∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun _ => borel _
  obtain ⟨ν, hν, hne, hfin⟩ := kpTraceCoverMeasure C (Nat.succ_pos r')
  obtain ⟨B, hB, ι, Vi, Wt, hAdd, hMod, τt, hτt, hspec, hmatch⟩ :=
    h K n hζ r' hr c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff C.hTor C.levels C.proj
      C.ε.val C.ε.property (fun v => (finitePlaceCompletionRingEquiv v).symm)
      (fun v => ⟨(finitePlaceCompletionContinuousMulEquiv v).symm.continuous,
        (finitePlaceCompletionContinuousMulEquiv v).continuous⟩)
      comparison_completion ν hν hne hfin S hsph hinf V u₀ u₁ hu₀ hu₁ hu hn hun W τ hτ ω hω
      (fun v => C.isHomeomorph_twisted v.1 (D v)) μ μt μZ μZt
  let : ∀ v : V, BorelSpace (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => ⟨rfl⟩
  let : ∀ v : V, BorelSpace (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension :=
    fun _ => ⟨rfl⟩
  let t := fun v (z : Test v) => Character.distribution (μ v) (τ v) (hτ v) z.f
  let T := fun i v (z : Test v) => Character.distribution (μt v) (τt i v) (hτt i v) z.ft
  have hp (z : ∀ v, Test v) : Summable (fun i => ∏ v, T i v (z v)) ∧
      (∏ v, t v (z v)) = B * ∑' i, ∏ v, T i v (z v) :=
    hmatch (fun v => (z v).f) (fun v => (z v).ft) (fun v => (z v).matching)
      (fun v => (z v).supercusp) (fun v => (z v).elliptic) (fun v => (z v).regular)
  obtain ⟨_, hA, hslice⟩ := kpTraceSlice t T B hB hp w x (fun v _ => hx v)
  let A := B / ∏ v ∈ Finset.univ.erase w, t v (x v)
  let m := fun i => ∏ v ∈ Finset.univ.erase w, T i v (x v)
  refine ⟨ι, fun i => Wt i w, fun i => hAdd i w, fun i => hMod i w,
    fun i => τt i w, fun i => hτt i w, fun i => A * m i, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨his, hi⟩ := (hspec i).2.2 w
    exact ⟨hi, kpTraceIsotypic C w.1 (hspec i).1 (τt i w) his hi⟩
  · obtain ⟨i, hmi, _⟩ := (hslice (x w)).2.2.1 (hx w)
    exact ⟨i, mul_ne_zero hA hmi⟩
  · intro f ft hf
    let z : Test w := ⟨f, ft, hf, fun hp => (hw₀ hp).elim,
      fun hp => (hp.elim hw₀ hw₁).elim, fun hp => (hw₁ hp).elim⟩
    have hsum : Summable (fun i => m i * T i w z) := (hslice z).1
    change Summable (fun i => A * m i * T i w z) ∧ t w z = ∑' i, A * m i * T i w z
    simp only [mul_assoc, tsum_mul_left]
    exact ⟨hsum.mul_left A, (hslice z).2.1⟩

end Langlands.KazhdanPatterson
