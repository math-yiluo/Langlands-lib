import Langlands.Covering.CentralCoverCentralQuotientGrowth
import Langlands.Covering.CentralCoverCompactOscillation
import Langlands.Covering.CentralCoverFixedProfileInterior
import Langlands.Covering.CentralCoverNormOneCuspidalFamilyRapidDecay
import Langlands.Global.AdelicRepresentationHeightExhaustion

/-! # Fixed-profile cuspidal finiteness on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "height" => adelicHeight F G rho
local notation "act" => coverSmoothLevelEnvelopingAction hπ hsmooth hcalc

/-- For a common choice of standard parabolic family and radical lifts, a cuspidal subspace of
rational-invariant functions at fixed level, compact profiles and central ideal is finite-dimensional. -/
def CoverFixedProfileCuspidalFinitenessStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hσ
  IsConnectedReductive G → 0 < N → IsClosedSubgroup rho →
  ∃ (P : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts P π σ),
    ∀ (L : Subgroup E) (hL : IsFiniteLevelSubgroup π L)
      (K : Subgroup (InfiniteAdelicGroupPoints F G)), CompactIwasawa.IsMaximalCompact K →
    ∀ (J : Ideal Z), Module.Finite ℂ (Z ⧸ J.restrictScalars ℂ) →
    ∀ (W : Submodule ℂ (infiniteSubgroupPreimage π K → ℂ)), FiniteDimensional ℂ W →
    ∀ V : Submodule ℂ (coverSmoothLevel π L),
      (∀ f ∈ V, IsLeftInvariantUnder σ.range f.val) →
      (∀ f ∈ V, ∀ z ∈ J, act hL z.val f = 0) →
      (∀ f ∈ V, HasCoverCompactProfiles K W f.val) →
      (∀ f ∈ V, HasModerateGrowth rho π f.val) →
      (∀ f ∈ V, lifts.IsCuspidalAlong P.top f.val) → FiniteDimensional ℂ V

private theorem isCuspidalAlong_enveloping
    {P : StandardParabolicFamily F G} (lifts : CoverStandardRadicalLifts P π σ)
    {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L) (f : coverSmoothLevel π L)
    (hf : IsLeftInvariantUnder σ.range f.val) (J : StandardIndex F G P.i P.ν)
    (hCusp : lifts.IsCuspidalAlong J f.val) (D : U) :
    lifts.IsCuspidalAlong J (act hL D f).val := by
  intro Q hQ
  let j := lifts.representedRadicalLift Q
  let hj := lifts.isLift_representedRadicalLift Q
  let rad := P.iU Q ≫ P.p Q
  have hRat (q : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range rad)) (x : E) :
      f.val (j q.val * x) = f.val x := by
    have hq : q.val.val ∈ rationalSubgroup F G := by
      obtain ⟨r, hr⟩ := q.property
      exact ⟨r.val, congrArg Subtype.val hr⟩
    rw [hj.rational q.val hq]
    exact hf _ ⟨_, rfl⟩ x
  obtain ⟨hct, hder, _⟩ := coverConstantTermDifferentiation F G (P.U Q) rad
    (P.compactSpace_radicalRationalQuotient Q) E π d hsmooth hcalc hπ j hj.continuous
    f.val (isSmoothFunction_of_coverSmoothLevel hL f) hRat
  have hzero : coverSubgroupConstantTerm rad j f.val = 0 :=
    (lifts.coverSubgroupConstantTerm_representedRadicalLift Q f.val).trans (hCusp Q hQ)
  have hderZero : coverEnvelopingValue hcalc hct D = 0 := by
    funext x
    have hs : IsArchimedeanSlice π (coverSubgroupConstantTerm rad j f.val) x
        (0 : InfinitePlotSmoothFunctions F G).val := by
      rw [hzero]
      exact Filter.Eventually.of_forall fun _ _ _ => rfl
    rw [coverEnvelopingValue_of_slice hcalc hπ hct D hs, map_zero]
    rfl
  rw [← lifts.coverSubgroupConstantTerm_representedRadicalLift]
  exact (hder D).symm.trans hderZero

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem exists_cover_height_growth (hN : 0 < N) {f : E → ℂ}
    (hf : HasModerateGrowth rho π f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ s : ℝ, 0 ≤ s ∧ ∀ x, ‖f x‖ ≤ s * height (π x) ^ R := by
  let scale : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
  have hscale : 0 < scale := pow_pos (by exact_mod_cast hN) _
  obtain ⟨C, hC, r, hr⟩ := hf
  refine ⟨max r 0, le_max_right _ _, C * (scale⁻¹) ^ r,
    mul_nonneg hC.le (Real.rpow_nonneg (inv_nonneg.mpr hscale.le) _), fun x => ?_⟩
  have hnorm : adelicSourceNorm F G rho (π x) = scale⁻¹ * height (π x) := by
    rw [show height (π x) = scale * adelicSourceNorm F G rho (π x)
      from adelicHeight_eq_scalar_mul_sourceNorm F G rho _, ← mul_assoc, inv_mul_cancel₀ hscale.ne',
      one_mul]
  have hOne := one_le_adelicHeight F G rho hN (π x)
  refine (hr x).trans ?_
  rw [hnorm, Real.mul_rpow (inv_nonneg.mpr hscale.le) (zero_le_one.trans hOne), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOne (le_max_left _ _))
    (mul_nonneg hC.le (Real.rpow_nonneg (inv_nonneg.mpr hscale.le) _))

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem coverFixedProfileCuspidalFiniteness :
    CoverFixedProfileCuspidalFinitenessStatement hπ hσ hsmooth hcalc rho := by
  classical
  intro hG hN hρ
  obtain ⟨P, lifts, S, _, hRep, hDecay⟩ :=
    coverNormOneCuspidalFamilyRapidDecay.{u, v, v} hsmooth hcalc rho hπ hσ hG hN
  refine ⟨P, lifts, ?_⟩
  intro L hL K hK J hJ W hW V hRat hAnn hProfile hGrow hCusp
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  have h1 (x : E) : 1 ≤ height (π x) := one_le_adelicHeight F G rho hN (π x)
  have h0 (x : E) : 0 ≤ height (π x) := zero_le_one.trans (h1 x)
  obtain ⟨m, z, C₀, k, hC₀, hGlobal⟩ :=
    coverCentralQuotientGrowth hπ hL hsmooth hcalc rho hN hG hρ J hJ
  let v (f : V) (j : Fin m) := act hL (z j).val f.val
  let φ (f : V) (j : Fin m) := (v f j).val
  have hSmooth (f : V) (j : Fin m) : IsSmoothFunction π (φ f j) :=
    isSmoothFunction_of_coverSmoothLevel hL (v f j)
  have hFix (f : V) (j : Fin m) : IsRightInvariantUnder L (φ f j) := (v f j).property.2.2
  have hInv (f : V) (j : Fin m) : IsLeftInvariantUnder σ.range (φ f j) := by
    intro b hb x
    simp only [φ, v, coverSmoothLevelEnvelopingAction_apply]
    exact (coverEnvelopingValue_left_covariant hcalc hπ
      (isSmoothFunction_of_coverSmoothLevel hL f.val) (z j).val b 1
      (fun y => (hRat f.val f.property b hb y).trans (one_mul _).symm) x).trans (one_mul _)
  have hCT (f : V) (j : Fin m) : lifts.IsCuspidalAlong P.top (φ f j) :=
    isCuspidalAlong_enveloping hπ hsmooth hcalc lifts hL f.val
      (hRat f.val f.property) P.top (hCusp f.val f.property) (z j).val
  have hBound (R : ℝ) (hR : 0 ≤ R) (D : U) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V, ∀ s : ℝ, 0 ≤ s →
        (∀ x, ‖f.val.val x‖ ≤ s * height (π x) ^ R) →
        ∀ x, ‖(act hL D f.val).val x‖ ≤ C * s * height (π x) ^ R := by
    obtain ⟨C, hC, h⟩ := coverFixedProfileDerivativeHeightBound hπ K hL hsmooth hcalc
      hG hK J hJ W hW rho hN hR D
    exact ⟨C, hC, fun f => h f.val (hAnn f.val f.property) (hProfile f.val f.property)⟩
  have hWord (R : ℝ) (hR : 0 ≤ R) (D : U) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V) (s : ℝ), 0 ≤ s →
        (∀ x, ‖f.val.val x‖ ≤ s * height (π x) ^ R) →
        ∀ j x, ‖(act hL D (v f j)).val x‖ ≤ C * s * height (π x) ^ R := by
    choose C hC hD using fun j : Fin m => hBound R hR (D * (z j).val)
    refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), fun f s hs hGrowth j x => ?_⟩
    have hb := hD j f s hs hGrowth x
    rw [map_mul, Module.End.mul_apply] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)) hs)
      (Real.rpow_nonneg (h0 x) _))
  let Fibre := (π ⁻¹' (normOneSubgroup F G : Set A) : Set E)
  let Values (f : V) : Set ℝ := insert 0 (range fun q : Fin m × Fibre => ‖φ f q.1 q.2.val‖)
  have hBdd (f : V) : BddAbove (Values f) := by
    obtain ⟨R, hR, s, hs, hval⟩ := exists_cover_height_growth rho hN (hGrow f.val f.property)
    obtain ⟨B, hB, hb⟩ := hDecay L hL (ULift.{v} (Fin m)) (fun j => φ f j.down) (fun _ => s)
      (fun _ => hs) (fun j => hSmooth f j.down) (fun j => hInv f j.down) (fun j => hFix f j.down)
      (fun j => hCT f j.down) R hR
      (fun w => by
        obtain ⟨C, hC, hw⟩ := hWord R hR (adelicDirectionalWordEnveloping hsmooth w)
        refine ⟨C, hC, fun j x => ?_⟩
        exact (hw f s hs hval j.down x).trans_eq (by ring)) 0
    refine ⟨B * s, ?_⟩
    rintro a (ha | ⟨⟨j, x⟩, rfl⟩)
    · rw [ha]
      exact mul_nonneg hB hs
    obtain ⟨q, hq⟩ := hRep x.val x.property
    have h := hb ⟨j⟩ _ hq
    rw [pow_zero, mul_one, hInv f j _ ⟨q, rfl⟩] at h
    exact h
  let size (f : V) : ℝ := sSup (Values f)
  have hsize (f : V) : 0 ≤ size f := le_csSup (hBdd f) (Set.mem_insert _ _)
  have hvals (f : V) (j : Fin m) (x : E) (hx : π x ∈ normOneSubgroup F G) :
      ‖φ f j x‖ ≤ size f :=
    le_csSup (hBdd f) (Set.mem_insert_of_mem _ (Set.mem_range_self (j, (⟨x, hx⟩ : Fibre))))
  let amp (f : V) := C₀ * size f
  have hAmp (f : V) : 0 ≤ amp f := mul_nonneg hC₀.le (hsize f)
  have hVal (f : V) (x : E) : ‖f.val.val x‖ ≤ amp f * height (π x) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact (hGlobal f.val (hAnn f.val f.property) _ (hsize f) (hvals f) x).trans_eq (by dsimp [amp]; ring)
  obtain ⟨B, hB, hTail⟩ := hDecay L hL (V × Fin m) (fun a => φ a.1 a.2) (fun a => size a.1)
    (fun a => hsize a.1) (fun a => hSmooth a.1 a.2) (fun a => hInv a.1 a.2)
    (fun a => hFix a.1 a.2) (fun a => hCT a.1 a.2) (k : ℝ) (Nat.cast_nonneg _)
    (fun w => by
      obtain ⟨C, hC, hw⟩ := hWord (k : ℝ) (Nat.cast_nonneg _) (adelicDirectionalWordEnveloping hsmooth w)
      refine ⟨C * C₀, mul_nonneg hC hC₀.le, fun q x => ?_⟩
      exact (hw q.1 _ (hAmp q.1) (hVal q.1) q.2 x).trans_eq (by dsimp [amp]; ring)) 1
  let Core := π ⁻¹' adelicHeightSublevel F G rho (2 * B + 1)
  have hCore : IsCompact Core :=
    hπ.isProperMap.isCompact_preimage (isCompact_adelicHeightSublevel F G rho hN hρ _)
  have hSmall (f : V) (j : Fin m) (x : E) (hx : x ∈ S) (hx' : x ∉ Core) :
      ‖φ f j x‖ ≤ size f / 2 := by
    have h := hTail (f, j) x hx
    simp only [pow_one] at h
    have hBX : 2 * B ≤ height (π x) := by
      have hh : ¬ height (π x) ≤ 2 * B + 1 := hx'
      linarith [lt_of_not_ge hh]
    apply (le_of_mul_le_mul_right _ (zero_lt_one.trans_le (h1 x)))
    calc
      ‖φ f j x‖ * height (π x) ≤ B * size f := h
      _ = (size f / 2) * (2 * B) := by ring
      _ ≤ (size f / 2) * height (π x) :=
        mul_le_mul_of_nonneg_left hBX (div_nonneg (hsize f) (by norm_num))
  obtain ⟨T, X, hT, hOsc⟩ := coverCompactOscillation hπ hL hsmooth hcalc Core hCore
  obtain ⟨D₀, hD₀⟩ := exists_nat_adelicHeight_bound_of_isCompact F G rho hN
    (hT.image hπ.isCoveringMap.continuous)
  let gen i := coverDirectionalEnveloping hsmooth (X i)
  choose D hD hDeriv using fun i => hWord (k : ℝ) (Nat.cast_nonneg _) (gen i)
  let Dsum := ∑ i, D i
  have hDsum : 0 ≤ Dsum := Finset.sum_nonneg fun i _ => hD i
  let Dbound := Dsum * C₀ * (D₀ : ℝ) ^ k
  have hDbound : 0 ≤ Dbound :=
    mul_nonneg (mul_nonneg hDsum hC₀.le) (pow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨O, hO, hO₁, hosc⟩ := hOsc Dbound (1 / 2) hDbound (by norm_num)
  have hNear (f : V) (j : Fin m) (x : E) (hx : x ∈ Core) (y : E) (hy : y ∈ O) :
      ‖φ f j (x * y) - φ f j x‖ ≤ size f / 2 := by
    have hDir (t : E) (ht : t ∈ T) (i : _) :
        ‖(act hL (gen i) (v f j)).val t‖ ≤ Dbound * size f := by
      have hd := hDeriv i f _ (hAmp f) (hVal f) j t
      rw [Real.rpow_natCast] at hd
      have hDi : D i ≤ Dsum := Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ i)
      have hHt : height (π t) ≤ (D₀ : ℝ) := hD₀ ⟨t, ht, rfl⟩
      exact hd.trans (calc
        _ ≤ Dsum * amp f * (D₀ : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right hDi (hAmp f))
            (pow_le_pow_left₀ (h0 _) hHt _) (pow_nonneg (h0 _) _) (mul_nonneg hDsum (hAmp f))
        _ = _ := by dsimp [Dbound, amp]; ring)
    exact (hosc (v f j) _ (hsize f) hDir x hx y hy).trans_eq (by ring)
  let Neighborhood (x : Core) : Set E := (fun y => x.val⁻¹ * y) ⁻¹' O
  have hNeighborhood (x : Core) : IsOpen (Neighborhood x) :=
    hO.preimage (continuous_const.mul continuous_id)
  have hCover : Core ⊆ ⋃ x : Core, Neighborhood x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change x⁻¹ * x ∈ O
    rwa [inv_mul_cancel]
  obtain ⟨Sample, hSample⟩ := hCore.elim_finite_subcover Neighborhood hNeighborhood hCover
  let sample : V →ₗ[ℂ] ((↥Sample × Fin m) → ℂ) :=
    { toFun := fun f q => φ f q.2 q.1.val.val
      map_add' f g := by
        funext q
        exact congrArg (fun u : coverSmoothLevel π L => u.val q.1.val.val)
          (map_add (act hL (z q.2).val) f.val g.val)
      map_smul' c f := by
        funext q
        exact congrArg (fun u : coverSmoothLevel π L => u.val q.1.val.val)
          (map_smul (act hL (z q.2).val) c f.val) }
  apply Module.Finite.of_injective sample
  have detect (f : V) (hf : sample f = 0) : f = 0 := by
    have hZero (x : Core) (hx : x ∈ Sample) (j : Fin m) : φ f j x.val = 0 :=
      congrFun hf (⟨x, hx⟩, j)
    have hSmallCore (x : E) (hx : x ∈ Core) (j : Fin m) : ‖φ f j x‖ ≤ size f / 2 := by
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp (hSample hx)
      obtain ⟨hgSample, hgO⟩ := Set.mem_iUnion.mp hg
      have h := hNear f j g.val g.property (g.val⁻¹ * x) hgO
      rwa [mul_inv_cancel_left, hZero g hgSample j, sub_zero] at h
    have hHalf : size f ≤ size f / 2 := by
      apply csSup_le ⟨0, Set.mem_insert _ _⟩
      rintro a (ha | ⟨⟨j, x⟩, rfl⟩)
      · rw [ha]
        exact div_nonneg (hsize f) (by norm_num)
      obtain ⟨q, hq⟩ := hRep x.val x.property
      change ‖φ f j x.val‖ ≤ size f / 2
      rw [← hInv f j _ ⟨q, rfl⟩ x.val]
      by_cases hCore : σ q * x.val ∈ Core
      · exact hSmallCore _ hCore j
      · exact hSmall f j _ hq hCore
    have hsf : size f = 0 := by linarith [hsize f]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have hx := hVal f x
    simp only [amp, hsf, mul_zero, zero_mul, norm_le_zero_iff] at hx
    exact hx
  intro f g hfg
  apply sub_eq_zero.mp
  apply detect
  rw [map_sub, hfg, sub_self]

end Langlands.Covering.CentralCover
