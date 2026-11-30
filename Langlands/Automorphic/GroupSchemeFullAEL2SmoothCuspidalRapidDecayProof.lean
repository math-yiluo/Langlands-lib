import Langlands.Automorphic.GroupSchemeFullAEL2SmoothCuspidalRapidDecayStatement
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalConvolutionRapidDecayProof
import Langlands.Global.AdelicSmoothVectorFactorizationProof

/-! # Reduced-cover rapid decay of smooth cuspidal Hilbert vectors

The theorem `groupSchemeFullAEL2SmoothCuspidalRapidDecay` proves
`GroupSchemeFullAEL2SmoothCuspidalRapidDecayStatement`, following Getz–Hahn, Corollary 9.6.5:
`adelicSmoothVectorFactorization` writes a finite-level, archimedean smooth cuspidal vector as a
finite sum of integrated actions of adelic test functions, and
`groupSchemeFullAEL2CuspidalConvolutionRapidDecay` gives each term a continuous representative
with rapid decay of all its derivatives on one common reduced norm-one set. The proof sums the
representatives and their bounds and intersects their finite levels. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Geometry.Manifold
  Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.PositiveRealTorus
  Langlands.GroupScheme RepresentationGrowth

universe u

section Slices

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "A∞" => InfiniteAdelicGroupPoints F G
local notation "I" => 𝓘(ℝ, smoothModel F d)

/-- Every finite slice `a ↦ f (pair a b)` is smooth on the infinite adelic group. -/
private def HasSmoothSlices (f : A → ℂ) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hsmooth
  ∀ b : FiniteAdelicGroupPoints F G, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun a => f (pair F G a b))

/-- A right-orbit derivative of a function with smooth finite slices has smooth finite slices. -/
private theorem hasSmoothSlices_direction (X : smoothModel F d)
    {f : A → ℂ} (hf : HasSmoothSlices hsmooth f) :
    HasSmoothSlices hsmooth (adelicDirectionalValue hsmooth X f) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  intro b
  simp_rw [adelicDirectionalValue_pair]
  exact contMDiff_groupDirectionalValue I X (hf b)

/-- A finite sum of functions with smooth finite slices has smooth finite slices, and each
right-orbit derivative of the sum is the sum of the derivatives. -/
private theorem hasSmoothSlices_sum_and_direction {Idx : Type*} (s : Finset Idx)
    (f : Idx → A → ℂ) (hf : ∀ i ∈ s, HasSmoothSlices hsmooth (f i)) :
    HasSmoothSlices hsmooth (∑ i ∈ s, f i) ∧
    ∀ X : smoothModel F d, adelicDirectionalValue hsmooth X (∑ i ∈ s, f i) =
      ∑ i ∈ s, adelicDirectionalValue hsmooth X (f i) := by
  classical
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => contMDiff_const, fun X => by
      funext x
      simp only [adelicDirectionalValue]
      rw [show (fun t : A∞ => (0 : A → ℂ) (x * ofInfinite F G t)) = fun _ => (0 : ℂ) from rfl,
        mvfderiv_const]
      rfl⟩
  | insert i s hi ih =>
    obtain ⟨hs, hD⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hiSmooth := hf i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    refine ⟨fun b => (hiSmooth b).add (hs b), fun X => ?_⟩
    rw [← hD X]
    funext x
    rw [← pair_projections F G x]
    simp only [Pi.add_apply, adelicDirectionalValue_pair]
    exact groupDirectionalValue_add I X (hiSmooth (finite F G x)) (hs (finite F G x)) _

/-- Every derivative word preserves smooth finite slices and commutes with finite sums. -/
private theorem iteratedDirectionalValue_sum {Idx : Type*} (s : Finset Idx)
    (f : Idx → A → ℂ) (hf : ∀ i ∈ s, HasSmoothSlices hsmooth (f i)) :
    ∀ w : List (smoothModel F d),
      (∀ i ∈ s, HasSmoothSlices hsmooth (adelicIteratedDirectionalValue hsmooth w (f i))) ∧
      adelicIteratedDirectionalValue hsmooth w (∑ i ∈ s, f i) =
        ∑ i ∈ s, adelicIteratedDirectionalValue hsmooth w (f i)
  | [] => ⟨hf, rfl⟩
  | X :: w => by
    obtain ⟨hw, hsum⟩ := iteratedDirectionalValue_sum s f hf w
    refine ⟨fun i hi => hasSmoothSlices_direction hsmooth X (hw i hi), ?_⟩
    simp only [adelicIteratedDirectionalValue_cons]
    rw [hsum]
    exact (hasSmoothSlices_sum_and_direction hsmooth s _ hw).2 X

end Slices

/-- The finite convolution expression gives the same form of rapid decay for
every smooth cuspidal Hilbert vector, with all proper periods vanishing pointwise. -/
theorem groupSchemeFullAEL2SmoothCuspidalRapidDecay :
    GroupSchemeFullAEL2SmoothCuspidalRapidDecayStatement.{u} := by
  intro F _ _ G _ _ hPD hG T i hi _ I _ e hc _ n ρ hn hρ
  dsimp only
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := reductiveChartedSpace F G hG
  classical
  let A := AdelicGroupPoints F G
  let Q := PositiveRationalQuotient F G T i
  let S := fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
  let μG : Measure A := Measure.haar
  let μQ := positiveRationalQuotientHaarMeasure F G T i
  let mk := LeftCosetSpace.mk (positiveRationalSubgroup F G T i)
  let π := fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
  have hπ : Archimedean.IsContinuousRepresentation π :=
    (fullAEL2CuspidalJointRightAction F G hPD hG T i hi I e hc).continuous
  obtain ⟨Ω, hΩ, hCover, hDecay⟩ :=
    groupSchemeFullAEL2CuspidalConvolutionRapidDecay F G hPD hG T i hi I e hc n ρ hn hρ
  refine ⟨Ω, hΩ, hCover, fun φ hInf hFin => ?_⟩
  obtain ⟨L, hL⟩ := hFin
  have hFixed (l : L) : π (ofFinite F G l) φ = φ := hL l
  obtain ⟨r, w, k, hk, hEq⟩ :=
    adelicSmoothVectorFactorization F G hG S π hπ L φ hInf hFixed
  let ψ (j : Fin r) : A → ℂ := rightConvolution F G (k j) (fun x => (w j).val (mk x))
  let out (j : Fin r) : S :=
    fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc μG (k j) (hk j).2.2.1 (w j)
  have hTotal : φ = ∑ j, out j := hEq
  choose v hv hRep hAE hBounds using
    fun j => hDecay (k j) (hk j).2.2.1 (hk j).2.1 (w j)
  let p : C(Q, ℂ) := ∑ j, v j
  have hValues : p ∘ mk = ∑ j, ψ j := by
    funext x
    simp only [Function.comp_apply, p, ContinuousMap.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hRep j x
  have hAEp : (φ.val : Q → ℂ) =ᵐ[μQ] p := by
    have he : φ.val = ∑ j, (out j).val :=
      congrArg (fullAEL2CuspidalInclusionLI F G hPD hG T i hi I e hc) hTotal |>.trans (map_sum _ _ _)
    rw [he]
    refine (Lp.coeFn_fun_finsetSum Finset.univ fun j => (out j).val).trans ?_
    have hsum := eventuallyEq_sum (s := Finset.univ)
      (fun j _ => hAE j)
    exact hsum.mono fun x hx => by
      simpa only [Finset.sum_apply, p, ContinuousMap.sum_apply] using hx
  have hSlices : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      HasSmoothSlices hG.smoothDimension_spec (ψ j) := by
    intro j _ b
    exact (reductive_isPlotSmooth_iff_contMDiff F G hG _).1 ((hv j).2.1 b)
  have hSmooth : IsAdelicSmoothFunction F G (p ∘ mk) := by
    choose U hU hInv using fun j => (hv j).2.2
    let K := ⨅ j, U j
    have hK : IsOpen (K : Set (FiniteAdelicGroupPoints F G)) := by
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite hU
    refine ⟨p.continuous.comp (LeftCosetSpace.continuous_mk _), fun b => ?_, K, hK, ?_⟩
    · rw [hValues]
      apply (reductive_isPlotSmooth_iff_contMDiff F G hG _).2
      exact (hasSmoothSlices_sum_and_direction hG.smoothDimension_spec Finset.univ ψ hSlices).1 b
    · intro l hl x
      rw [hValues]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => hInv j l ((Subgroup.mem_iInf.mp hl) j) x
  refine ⟨p, hAEp, hSmooth,
    (groupSchemeFullAEL2ContinuousCuspidality F G hPD hG T i hi I e hc p φ.val hAEp).mp
      φ.property, fun s m => ?_⟩
  choose B hB hBound using fun j => hBounds j s m
  refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hB j, fun x hx => ?_⟩
  rw [hValues, (iteratedDirectionalValue_sum hG.smoothDimension_spec Finset.univ ψ hSlices s).2,
    Finset.sum_apply]
  have hH : 0 ≤ adelicHeight F G ρ x ^ m :=
    pow_nonneg (zero_le_one.trans (one_le_adelicHeight F G ρ hn x)) m
  calc
    _ ≤ (∑ j, ‖adelicIteratedDirectionalValue hG.smoothDimension_spec s (ψ j) x‖) *
        adelicHeight F G ρ x ^ m := mul_le_mul_of_nonneg_right (norm_sum_le _ _) hH
    _ ≤ ∑ j, B j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hBound j x hx

end Langlands.Automorphic.GroupSchemeFunctions
