import Langlands.Geometry.Manifold.SmoothGroupHomLie
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicHeightMinimumLeviRestriction
import Langlands.Global.AdelicLeviFibreConvolution
import Langlands.Global.AdelicLeviFibreCuspidality
import Langlands.Global.AdelicNormOneCuspidalPairing
import Langlands.Global.AdelicNormOneCuspidalRapidDecay

/-! # Integrability of cuspidal Levi slices -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain MeasureTheory NumberField
open scoped Classical CategoryTheory.MonObj ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold
  AdelicGroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {d N : ℕ} (hsG : SmoothOfRelativeDimension d G.X.hom)
  (rho : MatrixRepresentation G (Fin N))

local notation "M" => fam.M J
local notation "j" => (fam.l J ≫ fam.p J)
local notation "ΓP" => parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)
local notation "Gₐ" => AdelicGroupPoints F G
local notation "Mₐ" => AdelicGroupPoints F M
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "jA" => map F M G j
local notation "j∞" => GroupScheme.affinePointsTarget M j (CommAlgCat.of F (InfiniteAdeleRing F))
local notation "jf" => GroupScheme.affinePointsTarget M j (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F))
local notation "hsM" => fam.leviSmooth J
local notation "WG" => smoothModel F d
local notation "WM" => smoothModel F (fam.leviDim J)
local notation "IG" => 𝓘(ℝ, WG)
local notation "IM" => 𝓘(ℝ, WM)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "fibre" => fam.leviFibre J

private local instance : IsAffineHom (M).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom
private local instance : IsAffine (M).X.left := fam.affineM J
private local instance : LocallyOfFiniteType (M).X.hom := fam.finiteTypeM J

private theorem isAdelicSmoothFunction_leviFibre {f : Gₐ → ℂ}
    (hf : IsAdelicSmoothFunction F G f) (g : Gₐ) :
    IsAdelicSmoothFunction F M (fibre f g) := by
  obtain ⟨hc, hs, L, hLo, hL⟩ := hf
  let c := (MulAut.conj (finite F G g)⁻¹).toMonoidHom.comp jf
  have hc' : Continuous c :=
    (IsTopologicalGroup.continuous_conj _).comp ((M).continuous_affinePointsTarget _ j)
  refine ⟨fam.continuous_leviFibre J hc g, ?_, L.comap c, hLo.preimage hc', ?_⟩
  · intro b
    let slice := subgroupFibreSmoothSlice j f hs (jA (ofFinite F M b) * g)
    have hSlice : functionInfiniteSlice F M (fibre f g) b = slice.val := by
      funext a
      rw [show slice.val a = _ from subgroupFibreSmoothSlice_apply j f hs _ a]
      change f (jA (pair F M a b) * g) = f (jA (ofInfinite F M a) * (jA (ofFinite F M b) * g))
      rw [← mul_assoc, ← map_mul, ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]
    exact hSlice.symm ▸ slice.property
  · intro b hb m
    have hb' : c b ∈ L := hb
    have hmap : jA (ofFinite F M b) = ofFinite F G (jf b) := by
      simp only [ofFinite_eq_pair, map_pair, map_one]
    have hconj : jf b * finite F G g = finite F G g * c b := by
      change jf b * finite F G g =
        finite F G g * ((finite F G g)⁻¹ * jf b * ((finite F G g)⁻¹)⁻¹)
      group
    have he : ofFinite F G (jf b) * g = g * ofFinite F G (c b) := by
      rw [← pair_projections F G g, ofFinite_eq_pair, ofFinite_eq_pair, pair_mul, pair_mul,
        one_mul, mul_one, hconj]
    change f (jA (m * ofFinite F M b) * g) = f (jA m * g)
    rw [map_mul, hmap, mul_assoc, he, ← mul_assoc, hL _ hb']

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem contMDiff_iteratedDirectionalOrbit
    {f : Gₐ → ℂ} (hf : IsAdelicSmoothFunction F G f) (s : List WG) (z : Gₐ) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsG
    ContMDiff IG IC ∞ (fun t : G∞ =>
      adelicIteratedDirectionalValue hsG s f (z * ofInfinite F G t)) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsG
  let := smoothLieGroup F G hsG
  have hfS (b : FiniteAdelicGroupPoints F G) :
      ContMDiff IG IC ∞ (fun x : G∞ => f (pair F G x b)) :=
    (isPlotSmooth_iff_contMDiff F G hsG _).mp (hf.2.1 b)
  let v := adelicIteratedDirectionalValue hsG s f
  have he : (fun t : G∞ => v (z * ofInfinite F G t)) =
      fun t => v (pair F G (infinite F G z * t) (finite F G z)) := by
    funext t
    conv_lhs => rw [← pair_projections F G z, ofInfinite_eq_pair, pair_mul, mul_one]
  change ContMDiff IG IC ∞ (fun t : G∞ => v (z * ofInfinite F G t))
  rw [he]
  have hv := ConstantTermDecay.contMDiff_adelicIteratedDirectionalValue (F := F) (G := G)
    hsG f s hfS (finite F G z)
  have hleft : ContMDiff IG IG ∞ (fun x : G∞ => infinite F G z * x) :=
    contMDiff_const.mul contMDiff_id
  exact hv.comp hleft

set_option maxHeartbeats 4200000 in
private theorem exists_leviFibre_directionalWord
    {f : Gₐ → ℂ} (hf : IsAdelicSmoothFunction F G f) (g : Gₐ) (s : List WM) :
    ∃ t : List WG, adelicIteratedDirectionalValue hsM s (fibre f g) =
      fibre (adelicIteratedDirectionalValue hsG t f) g := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hsM
  let := smoothChartedSpace F G hsG
  let := smoothLieGroup F G hsG
  let a := infinite F G g
  let θ : M∞ →* G∞ := (MulAut.conj a⁻¹).toMonoidHom.comp j∞
  have hj : ContMDiff IM IG ∞ j∞ := by
    apply (contMDiff_iff_coordinateSmooth F G IM hsG _).mpr
    exact ((contMDiff_iff_coordinateSmooth F M IM hsM (id : M∞ → M∞)).mp
      contMDiff_id).postcomp (j).hom.hom
  have hθ : ContMDiff IM IG ∞ θ :=
    (contMDiff_const.mul hj).mul contMDiff_const
  have hshift (x : M∞) : jA (ofInfinite F M x) * g = g * ofInfinite F G (θ x) := by
    have he : j∞ x * a = a * θ x := by
      change j∞ x * a = a * (a⁻¹ * j∞ x * (a⁻¹)⁻¹)
      group
    rw [map_ofInfinite, ← pair_projections F G g, ofInfinite_eq_pair, ofInfinite_eq_pair, pair_mul,
      pair_mul, one_mul, mul_one]
    exact congrArg (fun z => pair F G z (finite F G g)) he
  let tangent : WM →L[ℝ] WG := groupHomTangent IM IG θ
  refine ⟨s.map tangent, ?_⟩
  induction s with
  | nil => rfl
  | cons X s ih =>
    simp only [adelicIteratedDirectionalValue_cons, List.map_cons, ih]
    funext m
    let v := adelicIteratedDirectionalValue hsG (s.map tangent) f
    let z := jA m * g
    let orbit : G∞ → ℂ := fun t => v (z * ofInfinite F G t)
    have hOrbit : ContMDiff IG IC ∞ orbit :=
      contMDiff_iteratedDirectionalOrbit hsG hf (s.map tangent) z
    have he : (fun t : M∞ => v (jA (m * ofInfinite F M t) * g)) = orbit ∘ θ := by
      funext t
      change v (jA (m * ofInfinite F M t) * g) = v ((jA m * g) * ofInfinite F G (θ t))
      rw [map_mul, mul_assoc, hshift, mul_assoc]
    change mvfderiv IM (fun t : M∞ => v (jA (m * ofInfinite F M t) * g)) 1 X =
      mvfderiv IG orbit 1 (tangent X)
    rw [he]
    exact mvfderiv_comp_apply_of_eq (I := IG) (I' := IM) (g := orbit) (f := θ) (1 : M∞)
      (hOrbit.mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp)) (map_one θ) X

/-- Every Levi slice of a smooth relatively cuspidal function of uniform
derivative growth belongs to every `Lᵖ` on the norm-one rational Levi quotient. -/
def AdelicCuspidalLeviSliceLpStatement : Prop :=
  0 < N → ∀ f : Gₐ → ℂ,
    IsAdelicSmoothFunction F G f → IsLeftInvariantUnder F G ΓP f → fam.IsCuspidalAlong J f →
    ∀ R : ℝ, 0 ≤ R →
      (∀ s : List WG, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖adelicIteratedDirectionalValue hsG s f x‖ ≤ C * adelicHeight F G rho x ^ R) →
      ∀ (g : Gₐ) (p : ℝ≥0∞), MemLp (normOneRationalRestriction (fibre f g)) p
        (normOneRationalQuotientHaarMeasure F M)

theorem adelicCuspidalLeviSliceLp : fam.AdelicCuspidalLeviSliceLpStatement J hsG rho := by
  intro hN f hf hInv hCusp R hR hGrowth g p
  let hM := (fam.isCompatible J).levi.isConnectedReductive
  let rhoM := rho.restrict j
  let HG := adelicHeight F G rho
  let HM := adelicHeight F M rhoM
  let fM := fibre f g
  have hHM (m : Mₐ) : HM m = HG (jA m) := by
    simp only [HM, HG, adelicHeight, rhoM, adelicMatrix_restrict]
  have hsm := isAdelicSmoothFunction_leviFibre fam J hf g
  have hfM := fam.isLeftInvariantUnder_leviFibre J hInv g
  have hcm := fam.leviFibreCuspidality J f hf.1 hInv hCusp g
  have hGrowthM (s : List WM) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ m, ‖adelicIteratedDirectionalValue hsM s fM m‖ ≤ C * HM m ^ R := by
    obtain ⟨t, ht⟩ := exists_leviFibre_directionalWord fam J hsG hf g s
    obtain ⟨C, hC, h⟩ := hGrowth t
    have hG₀ (x : Gₐ) : 0 ≤ HG x := zero_le_one.trans (one_le_adelicHeight F G rho hN x)
    refine ⟨C * HG g ^ R, mul_nonneg hC (Real.rpow_nonneg (hG₀ _) _), fun m => ?_⟩
    rw [hHM, show fM = fibre f g from rfl, ht]
    calc
      _ ≤ C * HG (jA m * g) ^ R := h _
      _ ≤ C * (HG (jA m) * HG g) ^ R :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hG₀ _)
          (adelicHeight_mul_le F G rho hN _ _) hR) hC
      _ = _ := by rw [Real.mul_rpow (hG₀ _) (hG₀ _)]; ring
  obtain ⟨S, _, hCover, hDecay⟩ := adelicNormOneCuspidalRapidDecay hsM rhoM hM hN
  obtain ⟨C, _, hBound⟩ := hDecay fM hsm hfM hcm R hR hGrowthM 0
  apply memLp_normOneRationalRestriction hM hCover hsm.1 hfM (C := C) _ p
  simpa only [pow_zero, mul_one] using hBound

end Langlands.Global.StandardParabolicFamily
