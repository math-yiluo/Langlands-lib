import Langlands.Covering.CentralCoverRelativeCuspidalRapidDecay
import Langlands.Covering.CentralCoverParabolicSplitExponents
import Langlands.Global.AdelicShiftedMaximalDecay

/-! Maximal constant-term decay in a relative chamber on a finite central covering. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open PositiveRealTorus AdelicSiegelFactors RepresentationGrowth StandardParabolicFamily WeightedSiegel
open InfiniteAdelicGroupPoints StandardConstantTerm

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "B₀" => (Subtype.mk ∅ (empty_subset Δ) : Idx)
local notation "U[" J "]" => standardUnipotent fam.i fam.ν (Subtype.val J)
local notation "V[" J "]" => adelicPoints F G U[J]
local notation "L[" J "]" => adelicPoints F G (standardLevi fam.i fam.ν (Subtype.val J))
local notation "P[" J "]" => adelicPoints F G (standardParabolic fam.i fam.ν (Subtype.val J))
local notation "X[" J "]" => AdelicSubgroupPoints.RationalQuotient F G U[J]
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ (Standard.parabolicHom fam.i fam.ν ∅))
local notation "aG" => positiveMap F G fam.T fam.i fam.T (𝟙 fam.T)

include hπ hσ in
/-- A Levi-normalizing lift can pass a lifted parabolic point inside a function
invariant under the lifted minimal rational parabolic and adelic radical. -/
theorem leviNormalizing_swap {J : Idx} {b p : E} (hb : IsLiftedLeviNormalizingPoint (π := π) J b)
    (hp : π p ∈ P[J]) {f : E → ℂ} (hf : IsLeftInvariantUnder (j.coverCosetSubgroup J) f) (x : E) :
    f (b * (p * x)) = f (p * (b * x)) := by
  obtain ⟨l, hl, w, hw, hfac⟩ := StandardLeviFactorization.exists_levi_mul_unipotent
    fam.i fam.ν fam.connectedReductive fam.maximalSplit fam.generic J.property ((P[J]).inv_mem hp)
  have he : π p = w⁻¹ * l⁻¹ := by
    simpa only [inv_inv, mul_inv_rev] using congrArg Inv.inv hfac
  let u : V[J] := ⟨w⁻¹, (V[J]).inv_mem hw⟩
  let c := (j.lift J u)⁻¹ * p
  have hc : π c = l⁻¹ := by
    rw [show π c = u.val⁻¹ * π p by simp only [c, map_mul, map_inv, (j.isLift J).lift], he]
    exact inv_mul_cancel_left w⁻¹ l⁻¹
  have hbc : Commute b c := hb.2 c (by rw [hc]; exact (L[J]).inv_mem hl)
  have hu : j.lift J u ∈ j.coverCosetSubgroup J := Subgroup.mem_sup_right ⟨u, rfl⟩
  have hub := j.conj_mem_coverCosetSubgroup hπ hσ J b hb hu
  have hp' : p = j.lift J u * c := by simp [c]
  rw [hp', mul_assoc (j.lift J u), mul_assoc (j.lift J u), hf _ hu]
  have hmove : b * (j.lift J u * (c * x)) =
      (b * j.lift J u * b⁻¹) * (c * (b * x)) := by
    rw [← mul_assoc c, ← hbc.eq]
    group
  rw [hmove, hf _ hub]

include hπ hσ in
private theorem constantTerm_leviNormalizing_leftTranslate {Q J : Idx} (hQJ : Q ≤ J)
    {b : E} (hb : IsLiftedLeviNormalizingPoint (π := π) J b)
    {f : E → ℂ} (hf : IsLeftInvariantUnder (j.coverCosetSubgroup J) f) :
    j.constantTerm Q (fun x => f (b * x)) = fun x => j.constantTerm Q f (b * x) := by
  have hle : U[Q] ≤ standardParabolic fam.i fam.ν J.val :=
    (standardUnipotent_le_standardParabolic fam.i fam.ν Q.val).trans
      (((standardParabolicOrder F G fam.connectedReductive fam.T fam.i fam.maximalSplit
        fam.ν fam.generic).1 Q.val J.val Q.property J.property).1.mp hQJ)
  have hpoint (y : V[Q]) : π (j.lift Q y) ∈ P[J] := by
    rw [(j.isLift Q).lift]
    exact hle _ y.property
  funext x
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact j.leviNormalizing_swap hπ hσ hb (hpoint (Quotient.out y)) hf x

omit [IsTopologicalGroup E] in
private theorem constantTerm_eq_self_of_cosetInvariant {J : Idx} {f : E → ℂ}
    (hf : IsLeftInvariantUnder (j.coverCosetSubgroup J) f) : j.constantTerm J f = f := by
  let : IsClosed (V[J] : Set A) := isClosed_adelicPoints_standardUnipotent F G fam.i fam.ν J.val
  let : CompactSpace X[J] := compactSpace_standardUnipotent F G fam.i fam.ν
    fam.connectedReductive fam.maximalSplit fam.generic J.val J.property
  let : IsProbabilityMeasure (normalizedRationalQuotientHaarMeasure F G U[J]) :=
    normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[J]
  funext x
  change (∫ y : X[J], f (j.lift J (Quotient.out y) * x)
    ∂normalizedRationalQuotientHaarMeasure F G U[J]) = f x
  have he (y : X[J]) : f (j.lift J (Quotient.out y) * x) = f x :=
    hf _ (Subgroup.mem_sup_right ⟨_, rfl⟩) x
  simp_rw [he]
  simp

variable {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))

local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "W" => smoothModel F d
local notation "Jw" => Fin (Module.finrank ℝ W)
local notation "basisG" => Module.finBasis ℝ W
local notation "height" => adelicHeight F G rho

/-- Vanishing of a single maximal relative constant term gives arbitrary decay in
its simple root on the relative chamber, at the cost of the ambient derivative-growth bound. -/
def CoverShiftedMaximalDecayStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  0 < N → ∀ (J : Idx) (β : characterLattice fam.T), β ∈ J.val →
  ∀ (b : ℝ≥0ˣ) (n : ℕ) (r : ℝ), 0 ≤ r →
  ∀ (Ω : Set A) (K : Set E), IsCompact Ω → IsCompact K →
    Ω ⊆ ((map F (fam.P B₀) G (fam.p B₀)).toMonoidHom.range : Set A) →
  ∀ (Yf : Set Gf), IsCompact Yf → ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℂ) (hf : IsSmoothFunction π f),
    IsLeftInvariantUnder (j.coverCosetSubgroup J) f → IsRightInvariantUnder L f →
    j.constantTerm (fam.removeSimpleRoot J β) f = 0 →
    ∀ M : ℝ, 0 ≤ M →
    (∀ s : List Jw, s.length = n → ∀ x,
      ‖coverEnvelopingValue hcalc hf (adelicDirectionalWordEnveloping hG (s.map basisG)) x‖ ≤
        M * height (π x) ^ r) →
    ∀ p : E, π p ∈ Ω → ∀ a : intrinsicSubgroup F fam.T,
    (∀ α ∈ J.val, b ≤ normCharacter F fam.T α a) →
    ∀ t : E, π t = aG a → ∀ k ∈ K, finite F G (π (p * t * k)) ∈ Yf →
      ‖f (p * t * k)‖ ≤ C * relativeCharacterDecay (𝟙 fam.T) β a ^ n * M * height (aG a) ^ r

set_option maxHeartbeats 3200000 in
theorem coverShiftedMaximalDecay : j.CoverShiftedMaximalDecayStatement hπ hσ hG hcalc rho := by
  intro hN J β hβ b n r hr Ω K hΩ hK hΩP Yf hYf L hL
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let M := fam.omitSimpleRoot β
  let u := fam.iU M ≫ fam.p M
  let hgeom := (fam.isUnipotentRadical M).isGeometricUnipotentRadical
  obtain ⟨dU, hU⟩ := Classical.indefiniteDescription _
    (Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension (fam.U M).X.left _
      (fam.U M).X.hom hgeom.2.1 hgeom.2.2.1)
  obtain ⟨K', hK', _, Cd, hCd, hdec⟩ :=
    coverMaximalUnipotentDecay u hG hcalc fam.i fam.ν (𝟙 fam.T) (dU := dU) hπ
      fam.connectedReductive fam.maximalSplit fam.generic hU hgeom.2.2.1 hgeom.2.2.2.1
      β (J.property hβ) (fam.range_radical_eq_standardUnipotent M)
      (j.representedRadicalLift M) (j.isLift_representedRadicalLift M) Ω hΩ
      (fun _ hp => fam.minimalParabolic_adelicImage_le_normalizer_radical M (hΩP hp)) Yf hYf L hL b n K hK
  obtain ⟨D, hD, hheight⟩ := exists_compact_factors_height_bound rho hN Ω (π '' K') hΩ
    (hK'.image hπ.isCoveringMap.continuous)
  refine ⟨Cd * D ^ r, mul_nonneg hCd (Real.rpow_nonneg (zero_le_one.trans hD) _), ?_⟩
  intro f hf hfJ hfL hfCT Mw hMw hW p hp a ha t ht k hk hx
  obtain ⟨s, hs, sT, hsmap, hsT1, hch⟩ := fam.exists_splitComponent_shift J b a ha
  obtain ⟨c, hc⟩ := hπ.surjective (map F (fam.P J) G (fam.p J) s)
  have hc' : π c = aG sT := hc.trans hsmap
  have hmem : c ∈ coverPositiveSplitSubgroup fam π J := ⟨s, hs, hc.symm⟩
  have hNorm := coverPositiveSplit_isLiftedLeviNormalizingPoint fam J hπ
    ((coverPositiveSplitSubgroup fam π J).inv_mem hmem)
  let fs : E → ℂ := fun x => f (c⁻¹ * x)
  let q : coverSmoothLevel π L := ⟨f, hf.1, hf.2.1, hfL⟩
  have hfs : IsSmoothFunction π fs :=
    isSmoothFunction_of_coverSmoothLevel hL (coverSmoothLevelLeftTranslation c⁻¹ q)
  have hfsJ : IsLeftInvariantUnder (j.coverCosetSubgroup J) fs := by
    intro x hxy y
    change f (c⁻¹ * (x * y)) = f (c⁻¹ * y)
    rw [show c⁻¹ * (x * y) = (c⁻¹ * x * (c⁻¹)⁻¹) * (c⁻¹ * y) by group,
      hfJ _ (j.conj_mem_coverCosetSubgroup hπ hσ J c⁻¹ hNorm hxy)]
  have hfsΛ : IsLeftInvariantUnder Λ fs := fun x hx =>
    hfsJ x ((show Λ ≤ j.coverCosetSubgroup J from le_sup_left) hx)
  have hfsL : IsRightInvariantUnder L fs := by
    intro l hl x
    change f (c⁻¹ * (x * l)) = f (c⁻¹ * x)
    rw [← mul_assoc, hfL l hl]
  let Q := fam.removeSimpleRoot J β
  have hQJ : Q ≤ J := (fam.removeSimpleRoot_lt J hβ).le
  have heqQ : fam.interIndex M J = Q := Subtype.ext (inter_comm M.val J.val)
  have hfsCT : coverSubgroupConstantTerm u (j.representedRadicalLift M) fs = 0 := by
    rw [j.coverSubgroupConstantTerm_representedRadicalLift M, ← j.constantTerm_eq_self_of_cosetInvariant hfsJ,
      j.coverTopologicalStandardConstantTermComposition hπ hσ M J fs hfs.1 hfsΛ, heqQ]
    change j.constantTerm Q (fun x => f (c⁻¹ * x)) = 0
    rw [j.constantTerm_leviNormalizing_leftTranslate hπ hσ hQJ hNorm hfJ, hfCT]
    rfl
  have hpJ : π p ∈ P[J] := by
    obtain ⟨y, hy⟩ := fam.range_map_le_of_le (Q := B₀) (P := J) (empty_subset _) (hΩP hp)
    rw [← hy, ← (fam.isCompatible J).parabolic_eq]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  have hMove {g : E → ℂ} (hg : IsLeftInvariantUnder (j.coverCosetSubgroup J) g) (k' : E) :
      g (c⁻¹ * (p * (c * t) * k')) = g (p * t * k') := by
    rw [mul_assoc p, j.leviNormalizing_swap hπ hσ hNorm hpJ hg,
      show c⁻¹ * (c * t * k') = t * k' by group, ← mul_assoc p]
  have ht' : π (c * t) = aG (sT * a) := by rw [map_mul, hc', ht, map_mul]
  have hx' : finite F G (π (p * (c * t) * k)) ∈ Yf := by
    have hT : IsSplitTorus fam.T.toGrp := fam.maximalSplit.1.1
    have hcf : finite F G (π c) = 1 := by
      rw [hc']
      exact finite_positiveMap F G fam.T fam.i fam.T (𝟙 fam.T) hT sT
    simpa only [map_mul, hcf, one_mul] using hx
  let Mb := Mw * (D ^ r * height (aG a) ^ r)
  have hH (y : A) : 1 ≤ height y := one_le_adelicHeight F G rho hN y
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have ha₀ : 0 ≤ height (aG a) := zero_le_one.trans (hH _)
  have hMb : 0 ≤ Mb := mul_nonneg hMw (mul_nonneg (Real.rpow_nonneg hD₀ _) (Real.rpow_nonneg ha₀ _))
  have hDer (k' : E) (hk' : k' ∈ K') (_ : finite F G (π k') = finite F G (π k))
      (w : List Jw) (hw : w.length = n) :
      ‖coverEnvelopingValue hcalc hfs (adelicDirectionalWordEnveloping hG (w.map basisG))
        (p * (c * t) * k')‖ ≤ Mb := by
    let op := adelicDirectionalWordEnveloping hG (w.map basisG)
    let g := coverEnvelopingValue hcalc hf op
    have hg : IsLeftInvariantUnder (j.coverCosetSubgroup J) g := by
      intro y hy x
      simpa only [g, one_mul] using coverEnvelopingValue_left_covariant hcalc hπ hf op y 1
        (fun z => by rw [hfJ y hy z, one_mul]) x
    have htrans := congrArg (fun z : coverSmoothLevel π L => z.val (p * (c * t) * k'))
      (coverSmoothLevelEnvelopingAction_leftTranslation hπ hG hcalc hL op q c⁻¹)
    change coverEnvelopingValue hcalc hfs op (p * (c * t) * k') = g (c⁻¹ * (p * (c * t) * k')) at htrans
    rw [htrans, hMove hg]
    refine (hW w hw (p * t * k')).trans (mul_le_mul_of_nonneg_left ?_ hMw)
    rw [← Real.mul_rpow hD₀ ha₀]
    apply Real.rpow_le_rpow (zero_le_one.trans (hH _)) _ hr
    simpa only [map_mul, ht] using hheight (π p) hp (aG a) (π k') ⟨k', hk', rfl⟩
  have h := hdec p hp (sT * a) hch (c * t) ht' k hk hx' fs hfs
    (j.representedRadicalLift_rational_invariant M hfsΛ) hfsL hfsCT Mb hMb hDer
  change ‖f (c⁻¹ * (p * (c * t) * k))‖ ≤ _ at h
  have hroot : relativeCharacterDecay (𝟙 fam.T) β (sT * a) = relativeCharacterDecay (𝟙 fam.T) β a := by
    unfold relativeCharacterDecay
    rw [Category.id_comp, Subgroup.coe_mul, map_mul, hsT1 β hβ, one_mul]
  rw [hMove hfJ, hroot] at h
  calc ‖f (p * t * k)‖ ≤ Cd * relativeCharacterDecay (𝟙 fam.T) β a ^ n * Mb := h
    _ = _ := by dsimp only [Mb]; ring

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
