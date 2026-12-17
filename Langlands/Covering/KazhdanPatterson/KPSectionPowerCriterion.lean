import Langlands.Covering.KazhdanPatterson.KPSectionTraceCriterion

/-! # Trace comparison after taking convolution powers at the complex places -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global TraceFormula KTheory BaseChange JacquetLanglands HarmonicAnalysis
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (scalar)
open KPArchRadial KPArchRadial.ComplexPlace
open private scalar_unitary from Langlands.Covering.KazhdanPatterson.KPSectionAssembly
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "V" => Global.FinitePlace K
local notation "Kv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "X" => RationalGL K (r+1)
local notation "τ" => C.datum.localCocycle (.inl v)
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "B" => baseChange K Kv (r+1)
local notation "Sv" => kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v)
  (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
  (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c
local notation "τv" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
variable [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (m : Measure (GeneralLinear (r+1) ℂ)) [m.IsHaarMeasure] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

/-- Trace comparison at complex power index `d`, corresponding to `d+1`
factors in each convolution. -/
def HasKPSectionPowerTraceComparison (d : ℕ) (l : GeneralLinear (r+1) Kv → ℂ) (t : (τ).Extension → ℂ) : Prop :=
  ∀ (x : X), IsRegularElliptic (x ^ n) → ∀ w : V, w ≠ v →
    ∀ A : KPSectionAuxiliaries C v w x, ∃ f u a b, A.Assembled m l t d f u ∧
      KPSectionOperatorTraces C α f u a b ∧ a = ((n : ℂ) * kpSectionSplitScale n α) * b

variable {C v m α}

local notation "W" => KTheory.NumberFieldPlace K
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "D₀" => C.datum
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "hr" => Nat.succ_ne_zero r
local notation "F₀" => kpTraceAdelicLinearTest hr n
local notation "U₀" => kpTraceAdelicCoverTest D₀ C.levels C.proj hr hA
local notation "H₀" => AdelicGL.determinantNormOne K (r+1)
local notation "G₀" => AdelicGL K (r+1)

/-- Bi-unitary invariance persists under convolution and contains the scalar roots. -/
theorem kpSection_linearPower_scalar_all (d : ℕ) (i : NumberField.InfinitePlace K) (R : ℝ)
    (a : (KTheory.placeCompletion K (.inr i))ˣ) (ha : a ^ n = 1) (g : (L) (.inr i)) :
    linearPower (IsTotallyComplex.isComplex i) m n R d (scalar a * g) =
      linearPower (IsTotallyComplex.isComplex i) m n R d g := by
  let h := IsTotallyComplex.isComplex i
  let e := linearModel h (r+1)
  let φ : KTheory.placeCompletion K (.inr i) →+* ℂ := (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex h).toRingHom
  let b := Units.map φ.toMonoidHom a
  have hb : b ^ n = 1 := by unfold b; rw [← map_pow, ha, map_one]
  have he : e (scalar a) = scalar b := Matrix.GeneralLinearGroup.map_scalar φ a
  unfold linearPower
  rw [map_mul, he]
  exact ((biUnitary_radialSource (r+1) (NeZero.pos n) R).powers m d).2 _ ⟨scalar b, scalar_unitary b hb⟩

variable {d : ℕ}

/-- For any power index the cut can be made before selecting the operator
measures. Extraction then uses the same power factors for calibration. -/
theorem HasKPSectionPowerTraceComparison.rational {l : GeneralLinear (r+1) Kv → ℂ}
    {t : (τ).Extension → ℂ} (h : HasKPSectionPowerTraceComparison C v m α d l t)
    (hl : C.LocalTest (.inl v) l t)
    (hiL : ∀ a : (Kv)ˣ, a ^ n = 1 → ∀ g, l (scalar a * g) = l g)
    {x : X} (hx : HasKPSectionAuxiliaries C v x) :
    HasKPSectionMatchedMeasure τv l (t ∘ (j).symm) (B x) (Sv (B x)) := by
  obtain ⟨hx, w, i, hw, hv, hiw, ⟨P⟩⟩ := hx
  let := C.topology
  let := C.group
  obtain ⟨f,u,ha⟩ := P.exists_assembled m l t d
  obtain ⟨A,haA,hA'⟩ := exists_kpSectionTensorIsolation C (Nat.succ_pos r) α i hx.1 (ha.factors hl)
  obtain ⟨P',hp,hf,hu⟩ := P.cut i hiw A haA
  obtain ⟨f',u',a,b,h',ht,he⟩ := h x hx w hw P'
  have hiso : KPSectionIsolatedPair C (F₀ α 1 f') (U₀ α 1 u') x := by
    refine hA' f' u' ?_ (h'.factors hl) ?_
    · apply kpSection_tensorCutAt C i A
      · rintro (k | k) hk
        · by_cases hkv : k = v
          · subst k; rw [h'.linear,ha.linear,h'.cover,ha.cover]; exact ⟨rfl,rfl⟩
          rw [(h'.away k hkv).1,(h'.away k hkv).2,(ha.away k hkv).1,(ha.away k hkv).2]
          exact hp k fun heq => hk (congrArg Sum.inl heq)
        · rw [h'.arch.1 k,ha.arch.1 k,h'.arch.2 k,ha.arch.2 k]; exact ⟨rfl,rfl⟩
      · rw [(h'.away i hv).1,(ha.away i hv).1,hf]
      · rw [(h'.away i hv).2,(ha.away i hv).2,hu]
    · rintro (k | k)
      · by_cases hkv : k = v
        · subst k; rw [h'.linear]; exact hiL
        rw [(h'.away k hkv).1]; exact (P'.pair k).scalar_invariant
      · rw [h'.arch.1 k]; exact kpSection_linearPower_scalar_all d k _
  obtain ⟨htop, hlc, hsc, hc⟩ := kpTrace_adelic_topology K (r+1)
  let : SecondCountableTopology H₀ := TopologicalSpace.Subtype.secondCountableTopology (H₀ : Set G₀)
  obtain ⟨_, _, ν, _, _, hν⟩ := h'.tensorTrace hw hl ht
  obtain ⟨z⟩ := kpTrace_linear_measures ν x (kpTrace_elliptic_of_power x hx).1
  have hcal := kpSectionCalibration_of_archPowerFactors C m (Nat.succ_pos r) α hx z v h'.arch
    (fun k hk => by rw [(h'.away k hk).1]; exact P'.detects k) (h'.factors hl)
  rw [← h'.linear, ← h'.cover]
  exact kpSectionTensorTrace_extract C (Nat.succ_pos r) ν α v hν h'.match_away he hx hiso ⟨z,hcal⟩

namespace KPSectionPlaceEquiv
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {e : F ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPSectionPlaceEquiv e κ H c ε C) (he : Continuous e) (he' : Continuous e.symm)
  (hn : (n : F) ≠ 0)
local notation "G" => GeneralLinear (r+1) F
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
local notation "A" => KazhdanPatterson.generalLinearRingEquiv (r := r+1) e

include he he'

/-- Recover full local star matching from the power comparison for all
auxiliary families, assuming invariance under scalar roots on the linear side. -/
theorem match_of_powerTraceComparison (D : LocalSplitData (projection (σ))) (f : SchwartzBruhat G)
    (ft : @SchwartzBruhat (σ).Extension D.topology)
    (hl : C.LocalTest (.inl v) (f ∘ (A).symm) (ft ∘ P.Φ.symm ∘ (j)))
    (hi : ∀ a : Fˣ, a ^ n = 1 → ∀ g, f (scalar a * g) = f g)
    (h : HasKPSectionPowerTraceComparison C v m α d (f ∘ (A).symm) (ft ∘ P.Φ.symm ∘ (j))) :
    KPStarOrbitalMatch hn κ H c f ft := by
  intro x hx
  apply P.identity_of_rational he he' hn D f ft hx (kpSectionAuxiliaryWindow C v _)
  intro y hy _
  have hscalar (a : (Kv)ˣ) (ha : a ^ n = 1) (g : GeneralLinear (r+1) Kv) :
      (f ∘ (A).symm) (scalar a * g) = (f ∘ (A).symm) g := by
    let b := Units.map e.symm.toMonoidHom a
    have hb : b ^ n = 1 := by unfold b; rw [← map_pow, ha, map_one]
    have heq : (A).symm (scalar a) = scalar b := Matrix.GeneralLinearGroup.map_scalar e.symm.toRingHom a
    rw [Function.comp_apply, Function.comp_apply, map_mul, heq, hi _ hb]
  have h' := h.rational hl hscalar hy
  have ht : (ft ∘ P.Φ.symm ∘ (j)) ∘ (j).symm = ft ∘ P.Φ.symm := by
    funext z
    simp only [Function.comp_apply, MulEquiv.apply_symm_apply]
  rw [ht] at h'
  exact h'

end KPSectionPlaceEquiv
end Langlands.KazhdanPatterson
