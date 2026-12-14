import Langlands.Global.GeneralLinearResidualBlockSwapSourceIdentity
import Langlands.Global.GeneralLinearResidualBlockSwapPacketDetection

/-! # Vanishing of Hecke pairings for unequal blocks -/

noncomputable section

open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) I

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N B))
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "E" => blockSwapLineCoordinates F r t
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B

open Langlands.Aubert.General.RationalPointFamily (schemeWeylCharacterAction)
local notation "S" => smoothHeightProfiles
local notation "freq" => (fun x : H => 2 * Real.pi * x 0)

/-- The diagonal height density for an identity term with chart scale `a`
and real target coroot value `d`. -/
def blockSwapSourceDensity (a d : ℝ) (f : S) : H → ℂ :=
  heightAxisDensity freq (fun x => a⁻¹ * (freq x * d)) (fun _ => (|a⁻¹| : ℝ)) f

private theorem density_eq {a : ℝ} (ha : a ≠ 0) (d : H) (f : S) :
    blockSwapSourceDensity a (d 0) f = blockSwapGramLineValue
      (blockSwapContourWeight f.val (rescaleHeightProfile a f.val) (fun j => (d j : ℂ))) 0 := by
  funext x
  have he : compactHeightSpectralCoefficient f.val 0 x =
      heightProfileEval (freq x * Complex.I) f := by
    rw [heightProfileEval_eq, compactHeightSpectralCoefficient]
    congr 1
    funext j
    simp [shiftedHeightParameter, Subsingleton.elim j (0 : Fin 1)]
  have hw : (fun j => -conj ((freq x * Complex.I) * (d j : ℂ))) =
      (fun _ : Fin 1 => ((freq x * d 0 : ℝ) : ℂ) * Complex.I) := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [Complex.ofReal_mul (freq x) (d 0)]
    ring
  have hweight := blockSwapContourWeight_eq_conj_coefficients f.val (rescaleHeightProfile a f.val)
    (fun j => (d j : ℂ)) 0 x
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_add] at hweight
  rw [he, hw, heightProfileEval_rescale a ha, Complex.real_smul, map_mul, Complex.conj_conj] at hweight
  simp only [blockSwapGramLineValue, Complex.ofReal_zero, zero_add, hweight]
  simp only [
    blockSwapSourceDensity, heightAxisDensity, map_mul, Complex.conj_conj, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, mul_left_comm, mul_comm]

private theorem source_shift {a : ℝ} (ha : a ≠ 0) (d : H) (f : S) {s : ℝ} (hs : 1 < s) :
    Integrable (blockSwapSourceDensity a (d 0) f) ∧
    (∫ x, blockSwapGramLineValue (blockSwapContourWeight f.val (rescaleHeightProfile a f.val)
      (fun j => (d j : ℂ))) s x) = ∫ x, blockSwapSourceDensity a (d 0) f x := by
  have h := hasBlockSwapGramShift_const 1
  have hh := h.2.2 s hs f.property.1 f.property.2 (contDiff_rescaleHeightProfile a f.property.1)
    (hasCompactSupport_rescaleHeightProfile ha f.property.2) d
  rw [density_eq ha d]
  have hz : rightHalfPlanePoleNumerator (1 : ℂ → ℂ) 1 = 0 := h.2.1 id
  simpa only [show (fun _ : ℂ => (1 : ℂ)) = 1 from rfl, mul_one, hz,
    mul_zero, map_zero, add_zero] using hh.2

omit [NumberField F] in
set_option maxHeartbeats 1300000 in
private theorem exists_unique_source_index (hrt : r ≠ t) {b : ℕ}
    (e : Fin b ≃ (fam).LeviMatchingWeylIndex I I) : ∃ w : Fin b, ∀ v, v = w := by
  let j : (fam).LeviMatchingWeylIndex I I := ⟨1, by rw [inv_one, map_one]; exact Set.image_id _⟩
  refine ⟨e.symm j, fun v => e.eq_symm_apply.mpr ?_⟩
  exact Subtype.ext (blockSwapSourceMatching_eq_one F r t hrt (e v))

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
/-- A single imaginary integral gives the squared packet norm for unequal ranks. -/
theorem exists_blockSwapPacketL2_unequal [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)] (hrt : r ≠ t)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) (φ : A → ℂ)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I φ)
    (hc : (fam).IsCuspidalAlong I φ)
    (hsp : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) φ) :
    ∃ (U : S →ₗ[ℂ] Lp ℂ 2 dG) (a D : ℝ) (C : ℂ),
      (∀ x f, blockSwapProfilePairing F r t φ x f = ⟪x, U f⟫_ℂ) ∧
      ∀ f : S, Integrable (blockSwapSourceDensity a D f) ∧
        ⟪U f, U f⟫_ℂ = C * ∫ x, blockSwapSourceDensity a D f x := by
  obtain ⟨U, R, hU, hdiag⟩ := exists_blockSwapPacketL2 F r t hs φ hφ hc hsp
  let roots := GeneralLinearStandardFamily.relativeSimpleRootsEquivFinOne F B rfl
  obtain ⟨b, e, n, c, ret, a, R', cJ, ha, _, hn, hw, hr, hgram⟩ :=
    exists_blockSwapSourceGram F r t B rfl hs φ hφ hc hsp roots
  obtain ⟨w, hw'⟩ := exists_unique_source_index F r t hrt e
  let σ : H := fun _ => max R (max R' 1) + 1
  have h₁ : R < σ 0 := (le_max_left R _).trans_lt (lt_add_one _)
  have h₂ : max R' 1 < σ 0 := (le_max_right R _).trans_lt (lt_add_one _)
  let D := fun j => blockSwapSourceDirection F r t (c w) (ret w) (roots j)
  let L := fun k : K => (cJ : ℂ) * conj ((fam).inducingLeviPairingAt I φ φ k.val)
  refine ⟨U, a, D 0, ∫ k, L k ∂dK, blockSwapProfilePairing_eq_inner F r t hU, ?_⟩
  intro f
  have hshift := source_shift ha D f (max_lt_iff.mp h₂).2
  refine ⟨hshift.1, ((hdiag σ h₁ f).2.trans (hgram σ (max_lt_iff.mp h₂).1 f).2).trans ?_⟩
  rw [← hshift.2, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _) (fun v _ hv => (hv (hw' v)).elim)]
  rw [← integral_const_mul]
  have h1 := (hn w).symm.trans (blockSwapSourceMatching_eq_one F r t hrt (e w))
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    blockSwapSourceGramTerm_one F r t h1 (hw w) (hr w) hφ.1 roots (cJ : ℂ) k x)

open Langlands.Unramified

private theorem vanishing_of_source_density
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    {p : ℕ} [Fact p.Prime] (k : PadicField p) (Λ₀ : Eigenvalues ((r + t + 1) + 1))
    {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    (U : S →ₗ[ℂ] E₀) (x : E₀) (b D : ℝ) (C : ℂ)
    (hg : ∀ f : S, Integrable (blockSwapSourceDensity b D f) ∧
        ⟪U f, U f⟫_ℂ = C * ∫ x, blockSwapSourceDensity b D f x)
    (hL : ∀ j f, ⟪x, U (twoBlockProfileDifference r t a q k Λ₀ j f)⟫_ℂ = 0)
    (f : S) : ⟪x, U f⟫_ℂ = 0 := by
  let L := (innerSL ℂ x).toLinearMap.comp U
  let v := fun (_ : Unit) (y : H) => b⁻¹ * (freq y * D)
  let K₁ := fun (_ : Unit) (_ : H) => (↑|b⁻¹| : ℂ)
  have hbound (u : S) (_ : (0 : ℂ) * heightProfileEval 1 u = 0) :
      ‖L u‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖C‖ * ‖∑ w, ∫ y, heightAxisDensity freq (v w) (K₁ w) u y‖ := by
    change ‖⟪x, U u⟫_ℂ‖ ^ 2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x (U u)) 2).trans ?_
    have he : ‖U u‖ ^ 2 = ‖⟪U u, U u⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
    rw [mul_pow, he, (hg u).2, norm_mul, mul_assoc, Fintype.sum_unique]
    exact le_rfl
  by_contra hn
  exact (twoBlockProfile_detection r t a q k Λ₀ hq (L := L) (v := v) (k := K₁)
    (fun _ u => (hg u).1) hL hbound (f := f) hn).1 rfl

set_option maxHeartbeats 1500000 in
/-- The incomplete series of unequal blocks has zero pairing with any vector
annihilating the specified Hecke differences. -/
theorem blockSwapProfilePairing_eq_zero_of_ne [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)] (hrt : r ≠ t)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) (φ : A → ℂ)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I φ)
    (hc : (fam).IsCuspidalAlong I φ)
    (hsp : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) φ)
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    {p : ℕ} [Fact p.Prime] (k : PadicField p) (Λ₀ : Eigenvalues ((r + t + 1) + 1))
    (x : Lp ℂ 2 dG)
    (hL : ∀ j f, blockSwapProfilePairing F r t φ x (twoBlockProfileDifference r t a q k Λ₀ j f) = 0)
    (f : S) : blockSwapProfilePairing F r t φ x f = 0 := by
  obtain ⟨U, b, D, C, he, hg⟩ := exists_blockSwapPacketL2_unequal F r t hrt hs φ hφ hc hsp
  exact (he x f).trans (vanishing_of_source_density r t a hq k Λ₀ U x b D C hg
    (fun j u => (he x _).symm.trans (hL j u)) f)

open Langlands.Automorphic
open Langlands.Automorphic.DiscreteHeckeIsolation (blockSwapLineClass spehBlockCharacter)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

set_option maxHeartbeats 1700000 in
/-- Nonvanishing forces equality of the ranks before the analytic hypotheses
on the swap are used. -/
theorem equal_ranks_and_speh_of_blockSwapProfilePairing [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hcφ : (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ))
    (hsφ : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) (blockSwapSchemeSection F r t φ))
    (hp : r = t → ∃ s : ℝ, HasBlockSwapIntertwiningLinePoleProfile F r t φ s (IsBlockSwapSelfPair T T'))
    (hcont : r = t → ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g))
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    {p : ℕ} [Fact p.Prime] (k : PadicField p) (Λ₀ : Eigenvalues ((r + t + 1) + 1))
    (x : Lp ℂ 2 dG)
    (hL : ∀ j f, blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) x
      (twoBlockProfileDifference r t a q k Λ₀ j f) = 0)
    {f : S} (hne : blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) x f ≠ 0) :
    r = t ∧ Finset.univ.val.map (blockSwapLineClass T T' 1) =
      Finset.univ.val.map (fun j : Fin 2 =>
        (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 j)).isoClass⟩ :
          PositiveRankCuspidalClass F)) ∧
      twoBlockLineEigenvalues r t a q 1 = Λ₀ ∧
      ∃ α : ℂ, ∀ u : S, blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) x u =
        α * heightProfileEval 1 u := by
  have hrt : r = t := by
    by_contra h
    exact hne (blockSwapProfilePairing_eq_zero_of_ne F r t h hs _
      (isAutomorphicOn_blockSwapSchemeSection F r t hφ hs) hcφ hsφ a hq k Λ₀ x hL f)
  obtain ⟨s, hp'⟩ := hp hrt
  exact ⟨hrt, speh_of_blockSwapProfilePairing F r t hrt hT hT' hφ hs hcφ hsφ hp' (hcont hrt)
    a hq k Λ₀ x hL hne⟩

end Langlands.Global.GeneralLinearResidual
