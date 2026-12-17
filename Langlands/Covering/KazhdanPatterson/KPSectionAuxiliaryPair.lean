import Langlands.Covering.KazhdanPatterson.KPSectionSelectedFactor
import Langlands.Covering.KazhdanPatterson.KPFiniteAuxiliary
import Langlands.Covering.KazhdanPatterson.KPTraceLinearTensorSlices
import Langlands.Covering.KazhdanPatterson.KPAffineComparisonPair

/-! # Affine auxiliary tests with orbital detection and vanishing constant terms -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open Global GlobalClassFieldTheory.Reciprocity KTheory IsDedekindDomain
open JacquetLanglands GeneralLinear HarmonicAnalysis AffineGeneric ValuativeRel _root_.MeasureTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NumberField hiding FinitePlace InfinitePlace
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open private kpAffinePowerTest.constant_on_orbit from Langlands.Covering.KazhdanPatterson.KPAffinePowerTest
open private exists_residue_character from Langlands.Covering.KazhdanPatterson.KPAffineComparisonPair
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one
  residue_natCast_ne_zero_of_valuation_eq_one from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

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

/-- Finite matching tests with cuspidality on both sides and regular elliptic
support on the powered or projected argument. -/
structure KPSectionAuxiliaryPair (f : G → ℂ) (u : (τ).Extension → ℂ) : Prop where
  pair : KPSectionFinitePair C v f u
  linear_cusp : kpTraceLinearSupercusp («F» := F) f
  cover_cusp : ∃ D : LocalSplitData (projection σ),
    letI := D.topology
    letI : MeasurableSpace (σ).Extension := borel _
    ∃ a, u = a ∘ j ∧ IsCoverSupercuspForm σ a
  powered : ∀ x, f x ≠ 0 → IsRegularElliptic (x ^ n)
  projected : ∀ z, u z ≠ 0 → IsRegularElliptic z.right
  nonzero : ∃ x, f x = 1
  detects : ∀ x, f x ≠ 0 → KPSectionDetectsAt x f

section
variable [Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)]
  (D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))

private theorem selected_cusp :
    letI := D.topology
    letI : MeasurableSpace (σ).Extension := borel _
    ∀ u : SchwartzBruhat (σ).Extension, IsCoverSupercuspForm σ u →
      ∃ a, kpSectionSelectedFactor C v D u = a ∘ j ∧ IsCoverSupercuspForm σ a := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := D.t2Space
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro u hu
  let b := (Fintype.card (rootsOfUnity n F) : ℝ≥0)
  let U := kpTraceProjectedFactor (inl σ) (ε).val u
  have hU := kpTraceProjectedFactor_supercusp σ D h₀ rfl (ε).val u hu
  refine ⟨(b : ℂ) • (U : (σ).Extension → ℂ), rfl, ?_⟩
  intro I hI N hm hi μ hμ x y
  simp only [U, Pi.smul_apply, smul_eq_mul, integral_const_mul, hU I hI N hm hi μ hμ, mul_zero]

end

/-- Choose an affine test at a place of residue characteristic prime to $2n$.
The extra condition on two supplies a nontrivial residue character even in degree one. -/
theorem exists_kpSectionAuxiliaryPair (hv : HeightOneSpectrum.adicAbv K v (n : K) = 1)
    (h₂ : HeightOneSpectrum.adicAbv K v ((2 : ℕ) : K) = 1) :
    ∃ (f : G → ℂ) (u : (τ).Extension → ℂ), KPSectionAuxiliaryPair C v f u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let := Fintype.ofFinite (rootsOfUnity n F)
  let := Fintype.ofFinite (Residue F)
  have hζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  have habs := kpFiniteAuxiliary_abs (n := n) v hv
  have hk : (n : Residue F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  have htwo : ((2 : ℕ) : Residue F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one (kpFiniteAuxiliary_abs (n := 2) v h₂))
  have hζ₂ : (primitiveRoots 2 F).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  have hd (a d : Fin (r+1) → (F)ˣ) : (σ) (diagonalUnits a, diagonalUnits d) =
      torusPairing H c a d := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a d
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨S, ho, hc, hs, hi, _⟩ := kpAffineSplitting σ D hA hk
  obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (k := Residue F)
  obtain ⟨χ, hχ⟩ := exists_residue_character (by decide : 1 < 2) hζ₂ htwo
  let f := kpAffinePowerTest r n ϖ ψ χ
  let u := kpAffinePullback S ho hc D.continuous_projection (kpAffineEllipticTest r ϖ ψ χ)
  have hm : KPSectionPointwisePair h₀ κ H c ε f u := by
    refine ⟨?_, kpAffinePullback.pointwise (m := r) (K := κ) («H» := H) (c := c)
      (S := S) (ho := ho) (hc := hc) (hp := D.continuous_projection) (hn := h₀) (hζ := hζv)
      (Or.inr rfl) hd habs hs hϖ hψ hχ hi ε⟩
    intro a ha g
    have hp : (scalar a * g) ^ n = g ^ n := kpAffine_scalar_pow (n := n) ⟨a,ha⟩ g
    simp only [f, kpAffinePowerTest.value hζv hk hϖ hψ hχ, hp]
  obtain ⟨_, hone, hf, _, hr⟩ := kpAffinePowerTest_properties hζv hk r ϖ ψ χ hϖ hψ hχ
  obtain ⟨_, hu, _, ht⟩ := kpAffineCoverTest F r n _ σ S ho hc D.continuous_projection
    ϖ ψ χ hϖ hψ hχ hA hk hs
  refine ⟨f, kpSectionSelectedFactor C v D u, KPSectionPointwisePair.to_finite C v D hm, hf,
    ⟨D, selected_cusp C v D u hu⟩, fun x hx => (hr x hx).2.1,
    C.kpTraceSelectedFactor_elliptic v (Fintype.card (rootsOfUnity n F)) u (fun z hz => (ht z hz).2), hone, ?_⟩
  intro x hx
  exact kpSectionDetectsAt_of_constant hx
    (fun _ hz => kpAffinePowerTest.constant_on_orbit hζv hk hϖ hψ hχ hx hz)

end Langlands.KazhdanPatterson
