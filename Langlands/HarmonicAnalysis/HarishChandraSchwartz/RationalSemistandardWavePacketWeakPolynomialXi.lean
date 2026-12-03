import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalLeviXiComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviXiChamber
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOppositeConstantTermAnnihilators
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitConstantTermThreshold
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperPacketIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakConstantTermPolynomialBound

/-! # The polynomial spherical bound for an opposite weak constant term -/

noncomputable section

set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.Aubert.General Langlands.Aubert.General.RepresentedParabolic
open Langlands.BruhatTits.DynamicUnipotentContainment Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme Langlands.Jacquet Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

/-- A finite family of polynomial bounds by one nonnegative weight has one common degree
and one common constant whenever the polynomial base is at least one. -/
theorem exists_uniform_polynomial_bound_of_finite
    {V Ω X : Type*} {s : Set V} (hs : s.Finite) (F : V → Ω → X → ℝ)
    {Ξ H : X → ℝ} (hΞ : ∀ x, 0 ≤ Ξ x) (hH : ∀ x, 1 ≤ H x)
    (hb : ∀ Y : V, ∃ B > 0, ∃ d : ℕ, ∀ ω x, F Y ω x ≤ B * Ξ x * H x ^ d) :
    ∃ B > 0, ∃ d : ℕ, ∀ Y ∈ s, ∀ ω x, F Y ω x ≤ B * Ξ x * H x ^ d := by
  classical
  choose B hB d hd using hb
  let C := 1 + ∑ Y ∈ hs.toFinset, B Y
  let D := ∑ Y ∈ hs.toFinset, d Y
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun Y _ => (hB Y).le)
  refine ⟨C, hC, D, fun Y hY ω x => (hd Y ω x).trans ?_⟩
  have hYs : Y ∈ hs.toFinset := hs.mem_toFinset.mpr hY
  have hCY : B Y ≤ C := (Finset.single_le_sum (fun Z _ => (hB Z).le) hYs).trans
    (le_add_of_nonneg_left zero_le_one)
  have hDY : d Y ≤ D := Finset.single_le_sum (fun Z _ => Nat.zero_le (d Z)) hYs
  exact mul_le_mul (mul_le_mul_of_nonneg_right hCY (hΞ x)) (pow_le_pow_right₀ (hH x) hDY)
    (pow_nonneg (zero_le_one.trans (hH x)) _) (mul_nonneg hC.le (hΞ x))

namespace RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "rep" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (rep t)

section Cartan

variable (hi : IsMaximalSplitTorus i) {ξ : cocharacterLattice S} (hξ : IsGenericCocharacter i ξ)
  {J : Set (characterLattice S)} (hJ : J ⊆ simpleRelativeRoots i ξ)
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hMK : IsIwasawaPair ((standardParabolicPoints i ξ ∅).subgroupOf (standardLeviPoints i ξ J))
    (K.toSubgroup.subgroupOf (standardLeviPoints i ξ J)))
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hM : standardLevi i ξ J = Dynamic.centralizer χ)
  (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
  (t : Theta) (Y : Sections t)

set_option hygiene false in
local notation "L" => standardLeviPoints i ξ J
set_option hygiene false in
local notation "inc" => minimalLeviInclusion hG hi hξ J
set_option hygiene false in
local notation "Ξ" => rationalLeviXi hK hMK
set_option hygiene false in
local notation "height" => rationalHeight (F := F) ρ
set_option hygiene false in
local notation "W" k:arg ω:arg x:arg => weakPart
  (zpowersHom _ (dynamicCocharPoint χ τ))
  (dynamicConstantTerm χ τ (C.componentCoefficient t k ω)) ((standardLeviDynamicEquiv χ hM).symm x)

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
include hi hξ hJ hτ in
private theorem exists_norm_weakPart_le_polynomialXi_of_cartan
    {K₀ : OpenSubgroup (rationalPoints G)} (hK₀ : IsCompact (K₀ : Set (rationalPoints G)))
    (hcover : StandardLeviCartanCovering F i ξ J K₀.toSubgroup) :
    letI := hG.smooth
    (∀ Y' : Sections t, ∃ B > 0, ∃ d : ℕ, ∀ (ω : GlobalForm.OrbitPoint a ha mu t)
        (y : cocharacterLattice S), (∀ α ∈ J, 0 ≤ latticePairing S α y) →
      ‖W Y' ω (inc (minimalLeviUniformizer y))‖ ≤
        B * Ξ (inc (minimalLeviUniformizer y)) *
          (1 + height (minimalLeviUniformizer (i := i) (ν := ξ) y : rationalPoints G)) ^ d) →
    ∃ B > 0, ∃ d : ℕ, ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (x : L),
      ‖W Y ω x‖ ≤ B * Ξ x * (1 + height x) ^ d := by
  classical
  let := hG.smooth
  let e := standardLeviDynamicEquiv χ hM
  intro hchamber
  obtain ⟨F₀, hcover⟩ := hcover
  let KM := K₀.toSubgroup.subgroupOf L
  let jF (f : centralizerPoints i) : L := inc ⟨f, by
    rw [standardLeviPoints_empty_eq_centralizerPoints hG hi hξ]; exact f.2⟩
  let CLeft : Set L := (KM : Set L) * (jF '' (F₀ : Set (centralizerPoints i)))
  let CPairs : Set (rationalPoints G × rationalPoints G) :=
    ((Subtype.val : L → rationalPoints G) '' (KM : Set L)) ×ˢ
      ((fun l : L => (l : rationalPoints G)⁻¹) '' CLeft)
  have hKM : IsCompact (KM : Set L) :=
    (isClosed_standardLeviPoints i ξ J).isClosedEmbedding_subtypeVal.isCompact_preimage hK₀
  have hCL : IsCompact CLeft := hKM.mul (F₀.finite_toSet.image jF).isCompact
  have hCP : IsCompact CPairs := (hKM.image continuous_subtype_val).prod
    (hCL.image continuous_subtype_val.inv)
  have hsm : IsSmooth (act t) := productInducedSmoothOrbitRepresentation_isSmooth
    (decomposition t.1) (isClosed_radical t.1) (Model t).normCharacters (rep t)
    (d t.1).compact (isClosed_parabolic t.1) (d t.1).isCompact (Model t).continuous_normCharacters
    (d t.1).projection_continuous (d t.1).factorization (Model t).unitaryCoordinates.toMulEquiv
    (Model t).unitaryCoordinates_hasLaurent
  let Ys := (fun g => (act t) g Y) '' CPairs
  have hYs : Ys.Finite := finite_image_of_isSmoothVector (act t) (hsm Y) hCP
  have hXi0 (x : L) : 0 ≤ Ξ x := (rationalLeviXi_pos K.isOpen hK hG hi hξ hJ hMK x).le
  let chamber := {y : cocharacterLattice S // ∀ α ∈ J, 0 ≤ latticePairing S α y}
  let m₀ (y : chamber) := inc (minimalLeviUniformizer y.val)
  obtain ⟨B, hB, p, hBp⟩ := exists_uniform_polynomial_bound_of_finite hYs
    (fun Y' ω y => ‖W Y' ω (m₀ y)‖) (fun y => hXi0 (m₀ y))
    (fun y => le_add_of_nonneg_right (rationalHeight_nonneg ρ (m₀ y : rationalPoints G)))
    (fun Y' => by
      obtain ⟨b, hb, a', ha'⟩ := hchamber Y'
      exact ⟨b, hb, a', fun ω y => ha' ω y.val y.property⟩)
  let Ψ (x : L) := Ξ x * (1 + height x) ^ p
  have hΨ0 (x : L) : 0 ≤ Ψ x := mul_nonneg (hXi0 x)
    (pow_nonneg (add_nonneg zero_le_one (rationalHeight_nonneg ρ (x : rationalPoints G))) _)
  have hΨ : UniformTranslationBound Ψ := by
    have hb := (rationalLeviXi_uniformTranslationBound K.isOpen hK hG hi hξ hJ hMK)
      |>.mul_one_add_rpow hXi0 (fun x => rationalHeight_nonneg ρ (x : rationalPoints G))
        (fun x => rationalHeight_inv ρ (x : rationalPoints G))
        (fun x y => rationalHeight_mul_le ρ (x : rationalPoints G) (y : rationalPoints G)) (p : ℝ)
    simpa only [Real.rpow_natCast] using hb
  let H := (K.toSubgroup ⊓ rationalHeightSubgroup (F := F) ρ).subgroupOf L
  have hHo : IsOpen (H : Set L) :=
    (K.isOpen.inter (isOpen_rationalHeightSubgroup ρ)).preimage continuous_subtype_val
  let : CompactSpace (K.toSubgroup.subgroupOf L) := compactSpace_subgroupOf_standardLevi hK
  have hbi (k₁ k₂ : L) (hk₁ : k₁ ∈ H) (hk₂ : k₂ ∈ H) (x : L) : Ψ (k₁ * x * k₂) = Ψ x := by
    have h₁ : (k₁ : rationalPoints G) ∈ rationalHeightSubgroup (F := F) ρ := hk₁.2
    have h₂ : (k₂ : rationalPoints G) ∈ rationalHeightSubgroup (F := F) ρ := hk₂.2
    dsimp only [Ψ]
    rw [show Ξ (k₁ * x * k₂) = Ξ x from xi_mul_mul
      (fun p hp => standardLeviMinimalModulusOf_eq_one K.isOpen hK hG hi hξ hJ p hp) hk₁.1 hk₂.1 x,
      Subgroup.coe_mul, Subgroup.coe_mul, rationalHeight_mul_mul ρ h₁ h₂ (x : rationalPoints G)]
  obtain ⟨D₁, hD₁⟩ := hΨ.exists_uniform_left hΨ0 hHo
    (fun k hk x => by simpa only [mul_one] using hbi k 1 hk H.one_mem x) hCL.inv
  have hΨInv : UniformTranslationBound (fun x => Ψ x⁻¹) := by
    intro l r
    obtain ⟨A, hA⟩ := hΨ r⁻¹ l⁻¹
    refine ⟨A, fun x => ?_⟩
    simpa only [mul_inv_rev, mul_assoc] using hA x⁻¹
  obtain ⟨D₂, hD₂⟩ := hΨInv.exists_uniform_left (fun x => hΨ0 x⁻¹) hHo
    (fun k hk x => by
      simpa only [mul_inv_rev, one_mul] using hbi 1 k⁻¹ H.one_mem (H.inv_mem hk) x⁻¹) hKM
  have hreverse (l r x : L) (hl : l ∈ CLeft) (hr : r ∈ KM) :
      Ψ (l⁻¹ * x * r⁻¹) ≤ (|D₁| + 1) * (|D₂| + 1) * Ψ x := by
    have h₁ := hD₁ l⁻¹ (show l⁻¹ ∈ CLeft⁻¹ from by simpa using hl) (x * r⁻¹)
    have h₂ : Ψ (x * r⁻¹) ≤ D₂ * Ψ x := by
      simpa only [mul_inv_rev, inv_inv] using hD₂ r hr x⁻¹
    rw [mul_assoc]
    calc
      _ ≤ (|D₁| + 1) * Ψ (x * r⁻¹) := h₁.trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D₁]) (hΨ0 _))
      _ ≤ (|D₁| + 1) * ((|D₂| + 1) * Ψ x) := mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D₂]) (hΨ0 _))) (by positivity)
      _ = _ := by ring
  have hClosed : IsClosed (dynamicLeviPoints χ : Set (rationalPoints G)) := by
    rw [← show L = dynamicLeviPoints χ from congrArg SubgroupFunctor.rationalPointSubgroup hM]
    exact isClosed_standardLeviPoints i ξ J
  have hhalf (k : L) (hk : k ∈ KM) : dynamicHalfModulus χ (e.symm k) = 1 := by
    have hk' : (e.symm k : rationalPoints G) ∈ K₀ := hk
    have hv := HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen (unipotentPoints χ)
      (dynamicLeviPoints χ) (isClosed_unipotentPoints χ) (dynamicLeviPoints_le_normalizer_radical χ)
      hClosed K₀ hK₀ (p := e.symm k) hk'
    exact congrArg (fun c : ℂˣ => (c : ℂ)) hv
  let A := 1 + ∑ f ∈ F₀, ‖(dynamicHalfModulus χ (e.symm (jF f)))⁻¹‖
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨A * B * ((|D₁| + 1) * (|D₂| + 1)), by positivity, p, fun ω x => ?_⟩
  obtain ⟨k₁, k₂, f, u, hk₁, hk₂, hf, hu, hx⟩ := hcover x x.2
  obtain ⟨⟨y, rfl⟩, hy⟩ := hu
  have hy' (α : characterLattice S) (hα : α ∈ J) : 0 ≤ latticePairing S α y.toAdd := by
    have he := hy α hα
    rw [show y = Multiplicative.ofAdd y.toAdd from rfl, CocharacterUniformizer.characterNorm_latticeSection] at he
    have hq : (1 : ℝ) < LocalField.residueCardinality F := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    exact neg_nonpos.mp ((zpow_le_one_iff_right₀ hq).mp he)
  let l₁ : L := ⟨k₁, hk₁.2⟩
  let r : L := ⟨k₂, hk₂.2⟩
  let l := l₁ * jF f
  let y' : chamber := ⟨y.toAdd, hy'⟩
  have hl : l ∈ CLeft := ⟨l₁, hk₁.1, jF f, ⟨f, hf, rfl⟩, rfl⟩
  have hcp : ((r : rationalPoints G), (l : rationalPoints G)⁻¹) ∈ CPairs :=
    ⟨⟨r, hk₂.1, rfl⟩, ⟨l, hl, rfl⟩⟩
  let Y' := (act t) ((r : rationalPoints G), (l : rationalPoints G)⁻¹) Y
  have hY' : Y' ∈ Ys := ⟨_, hcp, rfl⟩
  have hdec : x = l * m₀ y' * r := by
    apply Subtype.ext
    have hY₀ : (m₀ y' : rationalPoints G) =
        rationalPoints.map i (CocharacterUniformizer.latticeSection F S y) := by
      change (inc (minimalLeviUniformizer y.toAdd) : rationalPoints G) = _
      rw [coe_minimalLeviInclusion, coe_minimalLeviUniformizer]
      simp only [uniformizerPowers, MonoidHom.comp_apply, RenardCartan.uniformizerSection_eq_latticeSection,
        ofAdd_toAdd]
    have hF : (jF f : rationalPoints G) = f := rfl
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hY₀]
    change _ = (k₁ * (jF f : rationalPoints G)) * _ * k₂
    rw [hF]
    exact hx
  have hΨ' : Ψ (m₀ y') ≤ (|D₁| + 1) * (|D₂| + 1) * Ψ x := by
    have he : l⁻¹ * x * r⁻¹ = m₀ y' := by rw [hdec]; group
    rw [← he]
    exact hreverse l r x hl hk₂.1
  have hct := hasDynamicConstantTerm_componentCoefficient C χ τ hτ t Y ω
  have heq : (⇑(C.componentCoefficient t Y' ω) : rationalPoints G → ℂ) =
      fun g => C.componentCoefficient t Y ω (((e.symm l : dynamicLeviPoints χ) : rationalPoints G) * g *
        ((e.symm r : dynamicLeviPoints χ) : rationalPoints G)) := by
    funext g
    change C.componentCoefficient t Y' ω g =
      C.componentCoefficient t Y ω ((l : rationalPoints G) * g * (r : rationalPoints G))
    simpa only [Y', inv_inv] using componentCoefficient_act C t
      ((r : rationalPoints G), (l : rationalPoints G)⁻¹) Y ω g
  have hcov := congrFun (weakPart_dynamicConstantTerm_translate χ τ hct (e.symm l) (e.symm r)) (e.symm (m₀ y'))
  have hcov' : W Y' ω (m₀ y') = dynamicHalfModulus χ (e.symm (jF f)) * W Y ω x := by
    have hl' : dynamicHalfModulus χ (e.symm l) = dynamicHalfModulus χ (e.symm (jF f)) := by
      rw [show l = l₁ * jF f from rfl, map_mul, dynamicHalfModulus_mul, hhalf l₁ hk₁.1, one_mul]
    rw [heq]
    rw [hl', hhalf r hk₂.1, mul_one, ← map_mul, ← map_mul, ← hdec] at hcov
    exact hcov
  let r₀ := dynamicHalfModulus χ (e.symm (jF f))
  have hnorm : ‖W Y ω x‖ = ‖r₀⁻¹‖ * ‖W Y' ω (m₀ y')‖ := by
    rw [hcov', norm_mul, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ (dynamicHalfModulus_ne_zero _ _), norm_one, one_mul]
  have hcoef : ‖r₀⁻¹‖ ≤ A :=
    (Finset.single_le_sum (fun x _ => norm_nonneg ((dynamicHalfModulus χ (e.symm (jF x)))⁻¹)) hf).trans
      (le_add_of_nonneg_left zero_le_one)
  have hb' : ‖W Y' ω (m₀ y')‖ ≤ B * Ψ (m₀ y') := by
    simpa only [Ψ, mul_assoc, m₀, coe_minimalLeviInclusion] using hBp Y' hY' ω y'
  calc
    ‖W Y ω x‖ = ‖r₀⁻¹‖ * ‖W Y' ω (m₀ y')‖ := hnorm
    _ ≤ A * (B * Ψ (m₀ y')) := mul_le_mul hcoef hb' (norm_nonneg _) hA.le
    _ ≤ A * (B * (((|D₁| + 1) * (|D₂| + 1)) * Ψ x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΨ' hB.le) hA.le
    _ = _ := by dsimp only [Ψ]; ring

end Cartan

variable (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ)
  (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
  (t : Theta) (q : SemistandardSpectralIndex i) (s : SemistandardLeviCompactTrace q K ν)
  (hCompact : (d t.1).compact = K)

include hi hν hK hPK hρ hτ hCompact in
/-- The opposite weak term of a fixed semistandard section has a spherical bound times
one fixed polynomial in the Levi height, uniformly over its unitary orbit. -/
theorem exists_norm_oppositeWeakConstantTerm_le_polynomialXi (Y : Sections t) :
    ∃ B > 0, ∃ p : ℕ, ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (x : levi q),
      ‖oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x‖ ≤
        B * s.model.literalXi s.isCompact s.iwasawa x *
          (1 + rationalHeight (F := F) ρ (x : rationalPoints G)) ^ p := by
  let := hG.smooth
  let r := C.presentation q
  let ζ := -r.cocharacter
  let χ := Dynamic.inverseCocharacter r.hom
  have hχ : χ = CommGroupScheme.groupHom ζ ≫ i := (groupHom_neg_cocharacter_comp r).symm
  obtain ⟨ξ, hξ, hRefine⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter_refining i ζ
  have hζ := isStandardCocharacter_simpleRootFace i ξ (xi := ζ) fun α hα =>
    have hp := simpleRelativeRoots_subset_positive i ξ hα
    hRefine α hp.1 hp.2.le
  let J := simpleRootFace i ξ ζ
  have hM : standardLevi i ξ J = Dynamic.centralizer χ := by
    rw [hχ]
    exact (standardLevi_eq_dynamic hG hi hξ hζ).1
  have hML : standardLeviPoints i ξ J = levi q := by
    apply congrArg SubgroupFunctor.rationalPointSubgroup
    rw [hM, Dynamic.centralizer_inverseCocharacter, r.levi_eq]
  obtain ⟨hMK, hXi⟩ := exists_rationalLeviXi_eq_literalXi (hG := hG) hi hξ hζ.subset hK s hML
  obtain ⟨K₀, hK₀, _, _, hbasis, _, hcover⟩ := hasSpecialPacketCompact hi ξ hG hξ
  have hPKξ := IsIwasawaPair.rationalChangeMinimal hG hi hν hξ hPK
  have hcomp := hasRationalXiLeviComparison_of_upperBound hG hi hξ hζ.subset K.isOpen hK hMK
    rationalXiUpperBound hK₀ hbasis (hcover ∅ (Set.empty_subset _)) hPKξ ρ hρ
  let e := standardLeviDynamicEquiv χ hM
  have hChamber (Y' : Sections t) : ∃ B > 0, ∃ p : ℕ,
      ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (y : cocharacterLattice S),
        (∀ α ∈ J, 0 ≤ latticePairing S α y) →
        ‖weakPart (zpowersHom _ (dynamicCocharPoint χ τ))
            (dynamicConstantTerm χ τ (C.componentCoefficient t Y' ω))
            (e.symm (minimalLeviInclusion hG hi hξ J (minimalLeviUniformizer y)))‖ ≤
          B * rationalLeviXi hK hMK (minimalLeviInclusion hG hi hξ J (minimalLeviUniformizer y)) *
            (1 + rationalHeight (F := F) ρ (minimalLeviUniformizer (i := i) (ν := ξ) y : rationalPoints G)) ^ p := by
    obtain ⟨b, hb, hThreshold⟩ := exists_semistandardOrbitConstantTermThreshold C hi hξ hζ χ hχ hM τ hτ t Y'
    obtain ⟨B, hB, hCoeff⟩ := exists_norm_sourceCoefficient_le_rationalXi hG hi hν hK hPK
      (Model t) (C.presentation t.1) (d t.1) hCompact (rep t) (center t) (central t) (mu t.1) (sq t) Y'
    let f : GlobalForm.OrbitPoint a ha mu t → rationalPoints G → ℂ := fun ω => C.componentCoefficient t Y' ω
    let fP : GlobalForm.OrbitPoint a ha mu t → dynamicLeviPoints χ → ℂ := fun ω => dynamicConstantTerm χ τ (f ω)
    have hfull := hasRationalConstantTermPolynomialBound_of_threshold hG hi hξ hK hPKξ hMK ρ hcomp
      (f := f) (Φ := fun ω x => fP ω (e.symm x)) ⟨b, hb.le, hThreshold⟩
      ⟨B, hB, fun ω g => by
        rw [rationalXi_changeMinimal hG hi hν hξ K.isOpen hK hPK hPKξ]
        exact hCoeff ω g⟩
    exact exists_norm_weakPart_le_rationalLeviXi_of_shifted_bound ρ hG hi hξ hζ hM τ hK hMK
      hρ hχ hτ fP hfull (oppositeConstantTermUniformAnnihilators C hi τ hτ t q Y')
  obtain ⟨B, hB, p, hbp⟩ := exists_norm_weakPart_le_polynomialXi_of_cartan C hi hξ hζ.subset hK hMK ρ
    χ hM τ hτ t Y hK₀ (hcover J hζ.subset) hChamber
  refine ⟨B, hB, p, fun ω x => ?_⟩
  let z := subgroupCongrContinuous hML.symm x
  have hz : (z : rationalPoints G) = (x : rationalPoints G) := rfl
  have hwp := hbp ω z
  have hu : subgroupCongrContinuous hML z = x := Subtype.ext hz
  rw [hXi z, hu, hz] at hwp
  exact hwp

end RationalSemistandard.WavePacketPairing
end Langlands.HarishChandraSchwartz
