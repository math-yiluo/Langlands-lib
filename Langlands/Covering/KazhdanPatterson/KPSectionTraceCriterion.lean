import Langlands.Covering.KazhdanPatterson.KPSectionAssemblyTrace

/-! # Local star matching from comparison of the initial traces -/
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

/-- For each auxiliary family, some assembly at the initial index has
compatible operator traces satisfying the split trace comparison. -/
def HasKPSectionTraceComparison (l : GeneralLinear (r+1) Kv → ℂ) (t : (τ).Extension → ℂ) : Prop :=
  ∀ (x : X), IsRegularElliptic (x ^ n) → ∀ w : V, w ≠ v →
    ∀ A : KPSectionAuxiliaries C v w x, ∃ f u a b, A.Assembled m l t 0 f u ∧
      KPSectionOperatorTraces C α f u a b ∧ a = ((n : ℂ) * kpSectionSplitScale n α) * b

variable {C v m α}

/-- Cut the auxiliary family at a spare place before using the comparison. -/
theorem HasKPSectionTraceComparison.rational {l : GeneralLinear (r+1) Kv → ℂ}
    {t : (τ).Extension → ℂ} (h : HasKPSectionTraceComparison C v m α l t)
    (hl : C.LocalTest (.inl v) l t)
    (hi : ∀ a : (Kv)ˣ, a ^ n = 1 → ∀ g, l (scalar a * g) = l g)
    {x : X} (hx : HasKPSectionAuxiliaries C v x) :
    HasKPSectionMatchedMeasure τv l (t ∘ (j).symm) (B x) (Sv (B x)) := by
  obtain ⟨hx, w, i, hw, hv, hiw, ⟨A⟩⟩ := hx
  let := C.topology
  let := C.group
  obtain ⟨A',his⟩ := A.isolate m i hv hiw α hx.1 hl hi
  obtain ⟨f,u,a,b,ha,ht,he⟩ := h x hx w hw A'
  exact ha.extract hw hl hx ht he (his ha)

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

omit [IsTotallyComplex K] [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)] in
/-- Transport the local match into the local coordinates of the adelic cover. -/
theorem finiteMatch {f : G → ℂ} {ft : (σ).Extension → ℂ} (h : KPStarOrbitalMatch hn κ H c f ft) :
    kpTraceFiniteMatch C v (f ∘ (A).symm) (ft ∘ P.Φ.symm ∘ (j)) := by
  intro y hy
  have ht : (ft ∘ P.Φ.symm ∘ (j)) ∘ (j).symm = ft ∘ P.Φ.symm := by
    funext z
    simp only [Function.comp_apply, MulEquiv.apply_symm_apply]
  rw [ht]
  exact P.transport he he' hn h y hy

/-- Recover full local star matching from the initial comparison for all
auxiliary families, assuming invariance under scalar roots on the linear side. -/
theorem match_of_traceComparison (D : LocalSplitData (projection (σ))) (f : SchwartzBruhat G)
    (ft : @SchwartzBruhat (σ).Extension D.topology)
    (hl : C.LocalTest (.inl v) (f ∘ (A).symm) (ft ∘ P.Φ.symm ∘ (j)))
    (hi : ∀ a : Fˣ, a ^ n = 1 → ∀ g, f (scalar a * g) = f g)
    (h : HasKPSectionTraceComparison C v m α (f ∘ (A).symm) (ft ∘ P.Φ.symm ∘ (j))) :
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
