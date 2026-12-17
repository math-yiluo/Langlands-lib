import Langlands.Covering.KazhdanPatterson.KPSectionPointwisePair
import Langlands.Covering.KazhdanPatterson.KPSectionTameFactors
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteFactors

/-! # Realizing the pointwise character sum at a finite place -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open Global GlobalClassFieldTheory.Reciprocity KTheory IsDedekindDomain
open JacquetLanglands GeneralLinear GeneralLinear.Iwasawa HarmonicAnalysis HarmonicAnalysis.Distribution
open NumberField hiding FinitePlace InfinitePlace
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "τ" => C.datum.localCocycle (.inl v)
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "h₀" => kpFinitePlace_natCast_ne_zero (n := n) v

section Selected
variable [Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)]
  (D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))
local notation "b" => (Fintype.card (rootsOfUnity n F) : ℝ≥0)

/-- Apply the unnormalized character sum in twisted coordinates and transport
it to the corresponding local factor of the adelic cover. -/
def kpSectionSelectedFactor (u : @SchwartzBruhat (σ).Extension D.topology) : (τ).Extension → ℂ :=
  letI := D.topology
  letI := D.isTopologicalGroup
  C.kpTraceSelectedFactor v b u

theorem kpSectionSelectedFactor_apply (u : @SchwartzBruhat (σ).Extension D.topology)
    (z : (σ).Extension) :
    kpSectionSelectedFactor C v D u ((j).symm z) =
      ∑ a : rootsOfUnity n F, u (inl σ a * z) * ((ε).val a : ℂ) := by
  let := D.topology
  have := D.isTopologicalGroup
  have hn : (Fintype.card (rootsOfUnity n F) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [kpSectionSelectedFactor, KPTraceCoverData.kpTraceSelectedFactor,
    KPTraceCoverData.kpTraceFiniteCoverFactor, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    MulEquiv.apply_symm_apply, kpTraceProjectedFactor, antiGenuineProjection_apply]
  rw [show ((b) : ℂ) = (Fintype.card (rootsOfUnity n F) : ℂ) by norm_cast, mul_inv_cancel_left₀ hn]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The sum gives a locally constant anti-genuine test and converts a pointwise
matching pair to a matching pair for the adelic coordinates. -/
theorem KPSectionPointwisePair.to_finite {f : SchwartzBruhat G}
    {u : @SchwartzBruhat (σ).Extension D.topology}
    (h : KPSectionPointwisePair h₀ κ H c ε f u) :
    KPSectionFinitePair C v f (kpSectionSelectedFactor C v D u) := by
  let := C.topology
  let := D.topology
  have := D.isTopologicalGroup
  have hj : IsHomeomorph j := C.isHomeomorph_twisted v D
  have hi : Continuous (j).symm := ((Equiv.isHomeomorph_iff (j).toEquiv).mp hj).2
  let e : (τ).Extension ≃ₜ (σ).Extension :=
    { (j).toEquiv with continuous_toFun := hj.continuous, continuous_invFun := hi }
  let U := kpTraceProjectedFactor (inl σ) (ε).val u
  have hc : IsLocallyConstant (kpSectionSelectedFactor C v D u) :=
    (U.locallyConstant.comp_continuous hj.continuous).comp (fun z => ((b) : ℂ) * z)
  refine ⟨⟨f.continuous, f.hasCompactSupport, hc.continuous,
    (U.hasCompactSupport.comp_homeomorph e).comp_left (mul_zero ((b) : ℂ)),
    C.kpTraceSelectedFactor_genuine v b u⟩, f.locallyConstant, hc, h.scalar_invariant, ?_⟩
  apply kpHeckeIntegralIdentity_of_pointwise h₀ κ H c
  intro y hy
  rw [Function.comp_apply, kpSectionSelectedFactor_apply]
  exact h.pointwise y hy

end Selected

/-- Detect any specified matrix with regular power at a finite place, including
places dividing the covering degree. -/
theorem exists_kpSectionFinitePair {x : G} (hx : IsRegularSemisimple (x ^ n)) :
    ∃ (f : G → ℂ) (u : (τ).Extension → ℂ), KPSectionFinitePair C v f u ∧ KPSectionDetectsAt x f := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let := Fintype.ofFinite (rootsOfUnity n F)
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  let := D.topology
  have hd (a d : Fin (r+1) → (F)ˣ) : (σ) (diagonalUnits a, diagonalUnits d) =
      torusPairing H c a d := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a d
  obtain ⟨f, u, h, hf, _⟩ := exists_kpSectionPointwisePair h₀ κ H c ε D
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl) hd hx Set.univ Filter.univ_mem
  exact ⟨f, kpSectionSelectedFactor C v D u, KPSectionPointwisePair.to_finite C v D h, hf⟩

end Langlands.KazhdanPatterson
