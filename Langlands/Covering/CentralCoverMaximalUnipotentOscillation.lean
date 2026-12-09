import Langlands.Covering.CentralCoverCompactCoordinateEstimate
import Langlands.Covering.CentralCoverUnipotentArchimedeanRepresentatives
import Langlands.Global.AdelicMaximalUnipotentContraction

/-! # Maximal-parabolic constant-term oscillation on a covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open AdelicSiegelFactors PositiveRealTorus AdelicSubgroupPoints NumberField
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]
  (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}

local notation "A" => AdelicGroupPoints F G
local notation "V" => SubgroupFunctor.range j
local notation "H" => adelicPoints F G V
local notation "Q₀" => RationalQuotient F G V
local notation "Γ" => AdelicSubgroupPoints.rationalSubgroup F G V
local notation "ν₀" => normalizedRationalQuotientHaarMeasure F G V
local notation "m" => AdelicGroupPoints.map F U G j

private theorem norm_sub_coverSubgroupConstantTerm_le (hUs : Smooth U.X.hom)
    (hconn : ConnectedSpace U.X.left) (hu : IsUnipotent U)
    (l : H →* E) (hl : Continuous l) (f : E → ℂ) (hf : Continuous f)
    (hfR : ∀ q : Γ, ∀ x : E, f (l q.val * x) = f x)
    (x : E) {B : ℝ} (hB : ∀ u : AdelicGroupPoints F U,
      ‖f (l (adelicRangeMap F j u) * x) - f x‖ ≤ B) :
    ‖f x - coverSubgroupConstantTerm j l f x‖ ≤ B := by
  let : IsClosed (H : Set A) := isClosed_adelicPoints_range F G j
  let : CompactSpace Q₀ := compactSpace_rationalQuotient_range_unipotent F j hUs hconn hu
  let : BorelSpace Q₀ := rationalQuotientBorelSpace F G V
  let : IsProbabilityMeasure ν₀ := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G V
  let a (q : Q₀) := f (l (Quotient.out q) * x)
  let g := LeftCosetSpace.lift Γ (fun y : H => f (l y * x)) (fun q y => by
    change f (l (q.val * y) * x) = f (l y * x)
    rw [map_mul, mul_assoc]
    exact hfR q (l y * x))
  have hg : Continuous g := (LeftCosetSpace.continuous_iff Γ).mpr
    (hf.comp (hl.mul continuous_const))
  have heq : a = g := funext fun q => congrArg g (Quotient.out_eq q)
  have hai : Integrable a ν₀ :=
    heq ▸ hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (q : Q₀) : ‖f x - a q‖ ≤ B := by
    obtain ⟨u, hq⟩ := adelicRangeMap_surjective F j (Quotient.out q)
    change ‖f x - f (l (Quotient.out q) * x)‖ ≤ B
    rw [← hq, norm_sub_rev]
    exact hB u
  change ‖f x - ∫ q, a q ∂ν₀‖ ≤ B
  have hc : (∫ _ : Q₀, f x ∂ν₀) = f x := by simp
  rw [← hc, ← integral_sub (integrable_const _) hai]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hb)).trans_eq (by simp)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
private theorem conjugate_lift (hπ : IsFiniteCentralCovering π) {N : Subgroup A}
    (l : N →* E) (hl : ∀ u : N, π (l u) = u.val)
    (hpow : Function.Surjective fun u : N => u ^ Nat.card π.ker) (g : E)
    (hg : ∀ u : N, π g * u.val * (π g)⁻¹ ∈ N) (z y : N)
    (hy : π g * z.val * (π g)⁻¹ = y.val) :
    g * l z * g⁻¹ = l y := by
  let c : N →* N := (((MulAut.conj (π g)).toMonoidHom).comp N.subtype).codRestrict N hg
  let l₁ := (MulAut.conj g).toMonoidHom.comp l
  let l₂ := l.comp c
  have hproj : π.comp l₁ = π.comp l₂ := by
    apply MonoidHom.ext
    intro u
    change π (g * l u * g⁻¹) = π (l (c u))
    rw [map_mul, map_mul, map_inv, hl, hl]
    rfl
  have hcy : c z = y := Subtype.ext hy
  exact (DFunLike.congr_fun (hπ.eq_of_comp_eq_of_power_surjective hpow hproj) z).trans
    (congrArg l hcy)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsClosedImmersion j.hom.hom.left]
  [IsTopologicalGroup E] in
private theorem lift_conjugate_mul (hπ : IsFiniteCentralCovering π) (hu : IsUnipotent U)
    [LocallyOfFiniteType U.X.hom] (l : H →* E) (hl : ∀ u : H, π (l u) = u.val)
    (p t : E) (hp : ∀ u : H, (π p)⁻¹ * u.val * π p ∈ H)
    (ht : ∀ u : H, (π t)⁻¹ * u.val * π t ∈ H)
    (z y : AdelicGroupPoints F U)
    (hy : (π t)⁻¹ * ((π p)⁻¹ * m z * π p) * π t = m y) :
    l (adelicRangeMap F j z) * (p * t) = p * t * l (adelicRangeMap F j y) := by
  let g := (p * t)⁻¹
  have hg (a : A) : π g * a * (π g)⁻¹ = (π t)⁻¹ * ((π p)⁻¹ * a * π p) * π t := by
    simp only [g, map_inv, inv_inv, map_mul, mul_inv_rev, mul_assoc]
  have hnorm (u : H) : π g * u.val * (π g)⁻¹ ∈ H :=
    (hg u.val).symm ▸ ht ⟨_, hp u⟩
  have he : π g * m z * (π g)⁻¹ = m y := (hg _).trans hy
  let : Finite π.ker := hπ.finite_ker.to_subtype
  have hpow : Function.Surjective fun u : H => u ^ Nat.card π.ker := by
    obtain ⟨q, hq⟩ := unipotentPointPowers F U hu (isAffineHom_of_isAffine _) inferInstance
      (Nat.card π.ker) Nat.card_pos
    intro u
    obtain ⟨w, rfl⟩ := adelicRangeMap_surjective F j u
    refine ⟨adelicRangeMap F j (w ≫ q), ?_⟩
    exact (map_pow (adelicRangeMap F j) _ _).symm.trans
      (congrArg (adelicRangeMap F j) (hq (CommAlgCat.of F (Adeles F)) w).1)
  have hlift := conjugate_lift hπ l hl hpow g hnorm
    (adelicRangeMap F j z) (adelicRangeMap F j y) he
  rw [← hlift]
  simp only [g, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

variable {T T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (rT : T₀ ⟶ T)
  {dU dG : ℕ} (hG : SmoothOfRelativeDimension dG G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG)

local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "U∞" => InfiniteAdelicGroupPoints F U
local notation "W" => smoothModel F dG
local notation "IG" => 𝓘(ℝ, W)
local notation "IU" => 𝓘(ℝ, smoothModel F dU)
local notation "j∞" => U.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))
local notation "aG" => positiveMap F G T i T₀ rT

/-- In a weak positive chamber the deviation from a covering maximal-parabolic constant
term gains the inverse archimedean root scale. Only the first basis derivatives on
enlarged compact right factors with the same finite projection enter the estimate. -/
def CoverMaximalUnipotentOscillationStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  IsFiniteCentralCovering π →
  IsConnectedReductive G → IsMaximalSplitTorus i → IsGenericCocharacter i ν →
  SmoothOfRelativeDimension dU U.X.hom → ConnectedSpace U.X.left → IsUnipotent U →
  ∀ α ∈ simpleRelativeRoots i ν,
  V = standardUnipotent i ν (simpleRelativeRoots i ν \ {α}) →
  ∀ (l : H →* E), IsUnipotentLift π σ H l →
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  ∀ (Ω : Set A), IsCompact Ω → Ω ⊆ (Subgroup.normalizer (H : Set A) : Set A) →
  ∀ (Yf : Set Gf), IsCompact Yf → ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
  ∀ (b : ℝ≥0ˣ) (K : Set E), IsCompact K →
  ∃ K' : Set E, IsCompact K' ∧ K ⊆ K' ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : E, π p ∈ Ω → ∀ a ∈ weakSimpleRootChamber F T₀ T rT G i ν b,
    ∀ t : E, π t = aG a →
    ∀ k ∈ K, finite F G (π (p * t * k)) ∈ Yf →
    ∀ (f : E → ℂ) (hf : IsSmoothFunction π f),
    (∀ q : Γ, ∀ x : E, f (l q.val * x) = f x) →
    IsRightInvariantUnder L f →
    ∀ M : ℝ, 0 ≤ M →
    (∀ k' ∈ K', finite F G (π k') = finite F G (π k) → ∀ s,
      ‖coverEnvelopingValue hcalc hf
        (coverDirectionalEnveloping hG (Module.finBasis ℝ W s)) (p * t * k')‖ ≤ M) →
    ‖f (p * t * k) - coverSubgroupConstantTerm j l f (p * t * k)‖ ≤
      C * relativeCharacterDecay rT α a * M

theorem coverMaximalUnipotentOscillation :
    CoverMaximalUnipotentOscillationStatement j i ν rT hG hcalc
      (dU := dU) (π := π) (σ := σ) := by
  intro hπ hRed hi hν hU hconn hu α hα hStd l hl
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F U hU
  let := smoothChartedSpace F G hG
  let (v : NumberField.InfinitePlace F) : FiniteDimensional ℝ v.Completion := inferInstance
  let : Smooth U.X.hom := hU.smooth
  intro Ω hΩ hNorm Yf hY L hL b K hK
  let ml := l.comp (adelicRangeMap F j)
  have hmlπ (y : AdelicGroupPoints F U) : π (ml y) = m y :=
    hl.lift (adelicRangeMap F j y)
  obtain ⟨D, hD, hrep⟩ := coverUnipotentArchimedeanRepresentatives j hπ
    (inferInstance : IsClosedImmersion j.hom.hom.left) hU.smooth hconn hu l hl Yf hY L hL
  obtain ⟨n, Q, hQ₀, hQs, hconj⟩ := adelicMaximalUnipotentContraction i ν rT j hU
    hRed hi hν α hα inferInstance hStd
  let B := Fin n → mixedEmbedding.mixedSpace F
  let ψ : B → G∞ := fun z => j∞ (Q.symm z)
  let ψlift : B → E := fun z => ml (ofInfinite F U (Q.symm z))
  have hψ : ContMDiff 𝓘(ℝ, B) IG ∞ ψ := by
    have hj : ContMDiff IU IG ∞ j∞ := by
      apply (contMDiff_iff_coordinateSmooth F G IU hG _).mpr
      exact ((contMDiff_iff_coordinateSmooth F U IU hU id).mp contMDiff_id).postcomp j.hom.hom
    exact hj.comp hQs
  have hψlift : Continuous ψlift :=
    ((hl.continuous.comp (continuous_adelicRangeMap F j)).comp
      (ofInfinite F U).continuous).comp Q.symm.continuous
  have hψπ (z : B) : π (ψlift z) = ofInfinite F G (ψ z) :=
    (hmlπ _).trans (AdelicGroupPoints.map_ofInfinite j _)
  have hψ₀ : ψlift 0 = 1 := by
    change ml (ofInfinite F U (Q.symm 0)) = 1
    rw [← hQ₀, Q.symm_apply_apply, map_one, map_one]
  let W₀ (pu : A × U∞) := pu.1⁻¹ * m (ofInfinite F U pu.2) * pu.1
  have hW₀ : Continuous W₀ :=
    (continuous_fst.inv.mul ((m).continuous.comp ((ofInfinite F U).continuous.comp
      continuous_snd))).mul continuous_fst
  let ΩU := m ⁻¹' (W₀ '' (Ω ×ˢ D))
  have hm : IsClosedEmbedding m := isClosedEmbedding_map_of_isClosedSubgroup F j
    (show IsClosedImmersion j.hom.hom.left from inferInstance)
  have hΩU : IsCompact ΩU := hm.isCompact_preimage ((hΩ.prod hD).image hW₀)
  obtain ⟨C₀, hC₀, hCconj⟩ := hconj ΩU hΩU b
  let e : ℝ := -1 / (Module.finrank ℚ F : ℝ)
  let R := C₀ * ((b : ℝ≥0) : ℝ) ^ e
  have hR : 0 ≤ R := mul_nonneg hC₀ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have hscale (a : intrinsicSubgroup F T₀) (ha : a ∈ weakSimpleRootChamber F T₀ T rT G i ν b) :
      relativeCharacterDecay rT α a ≤ ((b : ℝ≥0) : ℝ) ^ e := by
    apply Real.rpow_le_rpow_of_nonpos
    · exact_mod_cast b.ne_zero.bot_lt
    · exact_mod_cast (Units.val_le_val.mpr (ha α hα))
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
  let S := Metric.closedBall (0 : B) R
  let K' := (ψlift '' S) * K
  have hK' : IsCompact K' := ((isCompact_closedBall (0 : B) R).image hψlift).mul hK
  have hKK' : K ⊆ K' := by
    intro k hk
    exact Set.mem_mul.mpr ⟨_, ⟨0, Metric.mem_closedBall_self hR, rfl⟩, k, hk,
      by rw [hψ₀, one_mul]⟩
  obtain ⟨C₁, hC₁, hMean⟩ := coverCompactCoordinateEstimate hG hcalc ψ ψlift
    hπ hψlift hψπ hψ K hK R hR
  refine ⟨K', hK', hKK', C₁ * C₀, mul_nonneg hC₁ hC₀, ?_⟩
  intro p hp a ha t ht k hk hfinite f hf hfR hfL M hM hDer
  let x := p * t * k
  have hbound (z : B) (hz : z ∈ S) (s : Fin (Module.finrank ℝ W)) :
      ‖coverEnvelopingValue hcalc hf
        (coverDirectionalEnveloping hG (Module.finBasis ℝ W s)) (p * t * ψlift z * k)‖ ≤ M := by
    let k' := ψlift z * k
    have hk' : k' ∈ K' := Set.mem_mul.mpr ⟨_, ⟨z, hz, rfl⟩, k, hk, rfl⟩
    have hk'f : finite F G (π k') = finite F G (π k) := by
      simp only [k', map_mul, hψπ, finite_ofInfinite, one_mul]
    simpa only [k', mul_assoc] using hDer k' hk' hk'f s
  apply norm_sub_coverSubgroupConstantTerm_le j hU.smooth hconn hu l hl.continuous f hf.1 hfR x
  intro u
  obtain ⟨u₀, hu₀, q, hq⟩ := hrep u
  obtain ⟨k₀, hk₀⟩ := hq x hfinite
  have hqR : adelicRangeMap F j (AdelicGroupPoints.rational F U q) ∈ Γ :=
    ⟨rationalRangeMap F j q, (adelicRangeMap_rational F j q).symm⟩
  have hqf : f (ml (AdelicGroupPoints.rational F U q) * (ml u * x)) = f (ml u * x) :=
    hfR ⟨_, hqR⟩ (ml u * x)
  change ml (AdelicGroupPoints.rational F U q) * (ml u * x) =
    ml (ofInfinite F U u₀) * x * k₀.val at hk₀
  change ‖f (ml u * x) - f x‖ ≤ _
  rw [← hqf, hk₀, hfL k₀.val k₀.property]
  have hPmem (u : H) : (π p)⁻¹ * u.val * π p ∈ H := by
    have hn : (π p)⁻¹ ∈ Subgroup.normalizer (H : Set A) := inv_mem (hNorm hp)
    simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp hn u.val).mp u.prop
  have hpu : W₀ (π p, u₀) ∈ H := hPmem (adelicRangeMap F j (ofInfinite F U u₀))
  obtain ⟨z, hz⟩ := adelicRangeMap_surjective F j ⟨_, hpu⟩
  have hz' : m z = W₀ (π p, u₀) := congrArg Subtype.val hz
  have hzΩ : z ∈ ΩU := ⟨(π p, u₀), ⟨hp, hu₀⟩, hz'.symm⟩
  obtain ⟨y, hy, hyNorm⟩ := hCconj z hzΩ a ha
  have hyf : finite F G (m y) = 1 := by
    rw [← hy, hz']
    simp only [W₀, AdelicGroupPoints.map_ofInfinite, map_mul, map_inv, finite_ofInfinite,
      mul_one, inv_mul_cancel]
  let v : B := Q (infinite F U y)
  have hvS : v ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hyNorm.trans (mul_le_mul_of_nonneg_left (hscale a ha) hC₀)
  have hyInf : m y = ofInfinite F G (ψ v) := by
    apply (split F G).injective
    simp only [split_apply, infinite_map', hyf, infinite_ofInfinite, finite_ofInfinite,
      ψ, v, Q.symm_apply_apply]
  have hml : ml y = ψlift v := congrArg l
    (Subtype.ext (hyInf.trans (AdelicGroupPoints.map_ofInfinite j _).symm))
  have hTmem (u : H) : (aG a)⁻¹ * u.val * aG a ∈ H := by
    obtain ⟨w, hw⟩ := adelicRangeMap_surjective F j u
    obtain ⟨_, _, hW⟩ := hconj {w} isCompact_singleton b
    obtain ⟨w', hw', _⟩ := hW w (mem_singleton w) a ha
    rw [← hw]
    change (aG a)⁻¹ * m w * aG a ∈ H
    rw [hw']
    exact (adelicRangeMap F j w').prop
  have hTmem' (u : H) : (π t)⁻¹ * u.val * π t ∈ H := by rw [ht]; exact hTmem u
  have hbase : (π t)⁻¹ * ((π p)⁻¹ * m (ofInfinite F U u₀) * π p) * π t = m y := by
    rw [ht, ← hy, hz']
  have hliftConj : ml (ofInfinite F U u₀) * (p * t) = p * t * ml y :=
    lift_conjugate_mul j hπ hu l hl.lift p t hPmem hTmem' _ _ hbase
  have hx : ml (ofInfinite F U u₀) * x = p * t * ψlift v * k := by
    rw [← hml, ← hliftConj, mul_assoc]
  have h := hMean k hk v hvS (p * t) f hf M hM hbound
  rw [hψ₀, mul_one] at h
  rw [hx]
  exact h.trans (by
    calc
      C₁ * ‖v‖ * M ≤ (C₁ * (C₀ * relativeCharacterDecay rT α a)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyNorm hC₁) hM
      _ = (C₁ * C₀) * relativeCharacterDecay rT α a * M := by ring)

end Langlands.Covering.CentralCover
