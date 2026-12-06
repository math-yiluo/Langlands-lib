import Langlands.Automorphic.GeneralLinearFullAdelicComparison
import Langlands.Automorphic.GroupSchemeCuspidalConvolutionCompact
import Langlands.Global.AdelicBlockLeviInclusionCoordinates
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicNormOneCuspidalDecay
import Mathlib.Data.Finset.NoncommProd

/-! # Rapid decay of realized block coefficients on the norm-one Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Langlands.Automorphic

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints GeneralLinearGroupPoints GeneralLinearStandardFamily
open Langlands.GeneralLinear (BlockShape)
open GroupSchemeFunctions RepresentationGrowth

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

local notation "𝕜" => CommRingCat.of F
local notation "GLG" d => groupScheme (Fin d) 𝕜

private local instance (d : ℕ) : IsAffine (GLG d).X.left := isAffine_groupScheme (Fin d) _
private local instance (d : ℕ) : LocallyOfFiniteType (GLG d).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin d)).smooth
  inferInstance

private theorem realizedCuspidalCoefficient_rapidDecay {r N : ℕ}
    (rho : MatrixRepresentation (GLG (r + 1)) (Fin N))
    (hN : 0 < N) (hClosed : IsClosedSubgroup rho)
    (S : CuspidalOperatorRealization F r) (v : S.Space) :
    HasRapidDecayOnNormOneRepresentatives rho
      (ContinuousRationalFunctions.evaluate F (r + 1) (S.realization.toContinuous v) ∘
        adelicHomeomorph F (r + 1)) := by
  let d := r + 1
  let hG := isConnectedReductive_generalLinear F (Fin d)
  let hs := hG.smoothDimension_spec
  let hc := adelicDifferentialCommutator_of_smooth F (GLG d) hs
  let K := generalLinearStandardInfiniteCompact F d
  have hK := generalLinearStandardInfiniteCompact_isMaximalCompact F d
  have hS : S.realization ≤ uniformGeneralLinearOperatorRealization F d rho hN := by
    rw [uniformGeneralLinearOperatorRealization_eq_top F d rho hClosed hN]
    exact le_top
  let w := uniformRealizationAdelicCuspidalFormMap hs hc hClosed hG parabolicDynamic
    S.realization hS S.cuspidal v
  obtain ⟨hwAuto, hwCusp⟩ := (mem_adelicCuspidalSubrepresentation F (GLG d) K rho hs hc
    parabolicDynamic hG hClosed hK hN w.val).mp w.property.1
  have hNamed : w.val.val ∈ normalizedParabolicCuspidalSubrepresentation F (GLG d)
      parabolicDynamic hG :=
    (mem_normalizedParabolicCuspidalSubrepresentation_iff F (GLG d) parabolicDynamic hG _).mpr hwCusp
  have hEval : evaluate F (GLG d) w.val.val =
      ContinuousRationalFunctions.evaluate F d (S.realization.toContinuous v) ∘
        adelicHomeomorph F d := by
    funext g
    rw [← evaluate_continuousGeneralLinearEquiv_at_point F d w.val.val g]
    have h := congrArg Subtype.val
      ((finitePlotSmoothGeneralLinearEquiv F d).apply_symm_apply v.val.val)
    change continuousGeneralLinearEquiv F d w.val.val = S.realization.toContinuous v at h
    rw [h]
    rfl
  rw [← hEval]
  exact hasRapidDecayOnNormOneRepresentatives_of_cuspidal rho hG hN hClosed hs hK
    ((isAutomorphicFunctionOn_evaluate_iff F (GLG d) hs hc rho K w.val).mpr hwAuto)
    (hasZeroProperParabolicConstantTerms_of_normalized parabolicDynamic hG _ hNamed)

variable {n : ℕ} (B : BlockShape n)

local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n B)
local notation "Gᵢ" i => GLG (B.size i)
local notation "e" => blockLeviNormOneEquiv F B

omit [NumberField F] [CompactSpace (AdeleQuotient F)] in
private theorem isClosed_blockLeviBlockInclusion (i : Fin B.length) :
    IsClosedSubgroup (blockLeviBlockInclusion F B i) := by
  let projection := (leviIso F B).hom ≫ blockProjectionHom B 𝕜 i
  apply IsClosedSubgroup.of_comp_eq_id _ projection
  rw [blockLeviBlockInclusion, show projection = _ from rfl, Category.assoc, Iso.inv_hom_id_assoc]
  apply hom_ext_points
  intro T x
  apply (pointsEquiv (Fin (B.size i)) 𝕜 T).injective
  simp only [Grp.comp_hom_hom, ← Category.assoc, pointsEquiv_blockProjectionHom,
    blockLeviPointsEquiv_blockInclusionHom, Pi.mulSingle_eq_same, Grp.id_hom_hom, Category.comp_id]

/-- Products of realized cuspidal block coefficients have rapid decay on
representatives of the norm-one Levi quotient for any closed Levi embedding. -/
def RealizedBlockCoefficientRapidDecayStatement : Prop :=
  ∀ (d : Fin B.length → ℕ) (hd : ∀ i, d i + 1 = B.size i)
    (S : ∀ i, CuspidalOperatorRealization F (d i)) (v : ∀ i, (S i).Space)
    {N : ℕ} (rho : MatrixRepresentation M (Fin N)),
    0 < N → IsClosedSubgroup rho →
    HasRapidDecayOnNormOneRepresentatives rho (fun x =>
      ∏ i, ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
        ((hd i).symm ▸ blockLeviAdelicEquiv F B x i))

theorem realizedBlockCoefficientRapidDecay : RealizedBlockCoefficientRapidDecayStatement F B := by
  classical
  intro d hd S v N rho hN hClosed m
  let includeBlock (i : Fin B.length) := map F (Gᵢ i) M (blockLeviBlockInclusion F B i)
  let blockRho (i : Fin B.length) := blockLeviBlockInclusion F B i ≫ rho
  let value (i : Fin B.length) : AdelicGroupPoints F (Gᵢ i) → ℂ :=
    fun x => ContinuousRationalFunctions.evaluate F (d i + 1)
      ((S i).realization.toContinuous (v i)) ((hd i).symm ▸ adelicHomeomorph F (B.size i) x)
  have hDecay (i : Fin B.length) : HasRapidDecayOnNormOneRepresentatives (blockRho i) (value i) := by
    have hi := (isClosed_blockLeviBlockInclusion F B i).comp hClosed
    have hTransfer {r s : ℕ} (hrs : r + 1 = s) (S' : CuspidalOperatorRealization F r)
        (v' : S'.Space) (σ : MatrixRepresentation (GLG s) (Fin N)) (hσ : IsClosedSubgroup σ) :
        HasRapidDecayOnNormOneRepresentatives σ
          (fun x => ContinuousRationalFunctions.evaluate F (r + 1) (S'.realization.toContinuous v')
            (hrs.symm ▸ adelicHomeomorph F s x)) := by
      subst s
      exact realizedCuspidalCoefficient_rapidDecay F σ hN hσ S' v'
    exact hTransfer (hd i) (S i) (v i) (blockRho i) hi
  choose C hC hRep using fun i => hDecay i m
  let H := adelicHeight F M rho
  have hH (z : AdelicGroupPoints F M) : 0 ≤ H z :=
    zero_le_one.trans (one_le_adelicHeight F M rho hN z)
  refine ⟨H 1 ^ m * ∏ i, C i, mul_nonneg (pow_nonneg (hH _) _) (Finset.prod_nonneg fun i _ => hC i),
    fun x => ?_⟩
  choose a ha using fun i => hRep i (e x i)
  let y := (e).symm fun i => rationalNormOne F (Gᵢ i) (a i)
  have hyCoords : e y = fun i => rationalNormOne F (Gᵢ i) (a i) :=
    (e).apply_symm_apply _
  have hy : y ∈ rationalNormOneSubgroup F M := by
    apply (blockLeviNormOneEquiv_rational F B y).mp
    rw [hyCoords]
    exact fun i => ⟨a i, rfl⟩
  obtain ⟨q, hq⟩ := hy
  use q
  let z := rationalNormOne F M q * x
  have hz (i : Fin B.length) : e z i = rationalNormOne F (Gᵢ i) (a i) * e x i := by
    change e (rationalNormOne F M q * x) i = _
    rw [hq, map_mul, Pi.mul_apply, hyCoords]
  have hVal (i : Fin B.length) : ContinuousRationalFunctions.evaluate F (d i + 1)
      ((S i).realization.toContinuous (v i)) ((hd i).symm ▸ blockLeviAdelicEquiv F B z.val i) =
        value i (e z i).val := by
    simp only [value, adelicHomeomorph_blockLeviNormOneEquiv]
  let xi (i : Fin B.length) := includeBlock i (e z i).val
  have hProd : ((List.finRange B.length).map xi).prod = z.val := by
    have hCoords (i : Fin B.length) :
        blockLeviAdelicEquiv F B (xi i) =
          Pi.mulSingle i (blockLeviAdelicEquiv F B z.val i) := by
      rw [show xi i = map F (Gᵢ i) M (blockLeviBlockInclusion F B i) (e z i).val from rfl,
        blockLeviAdelicEquiv_blockLeviBlockInclusion, adelicHomeomorph_blockLeviNormOneEquiv]
    apply (blockLeviAdelicEquiv F B).injective
    rw [map_list_prod, List.map_map]
    have hMap : (blockLeviAdelicEquiv F B) ∘ xi =
        fun i => Pi.mulSingle i (blockLeviAdelicEquiv F B z.val i) := funext hCoords
    rw [hMap]
    refine (Finset.noncommProd_toFinset _ _ ?_ (List.nodup_finRange _)).symm.trans ?_
    · intro i _ j _ _
      exact Pi.mulSingle_apply_commute (blockLeviAdelicEquiv F B z.val) i j
    · simpa only [List.toFinset_finRange] using
        Finset.noncommProd_mulSingle (blockLeviAdelicEquiv F B z.val)
  have hHeightList (l : List (Fin B.length)) :
      H (l.map xi).prod ≤ H 1 * (l.map fun i => H (xi i)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      calc
        H (xi i * (l.map xi).prod) ≤ H (xi i) * H (l.map xi).prod :=
          adelicHeight_mul_le F M rho hN _ _
        _ ≤ H (xi i) * (H 1 * (l.map fun j => H (xi j)).prod) :=
          mul_le_mul_of_nonneg_left ih (hH _)
        _ = _ := by ring
  have hHeight : H z.val ≤ H 1 * ∏ i, H (xi i) := by
    rw [← hProd, ← List.prod_ofFn, List.ofFn_eq_map]
    exact hHeightList (List.finRange B.length)
  have hFactor (i : Fin B.length) : ‖value i (e z i).val‖ * H (xi i) ^ m ≤ C i := by
    rw [show H (xi i) = adelicHeight F (Gᵢ i) (blockRho i) (e z i).val from
      adelicHeight_map_eq_adelicHeight_comp _ _ _, hz]
    exact ha i
  change ‖∏ i, ContinuousRationalFunctions.evaluate F (d i + 1)
    ((S i).realization.toContinuous (v i)) ((hd i).symm ▸ blockLeviAdelicEquiv F B z.val i)‖ *
      H z.val ^ m ≤ _
  simp_rw [hVal, norm_prod]
  calc
    (∏ i, ‖value i (e z i).val‖) * H z.val ^ m
        ≤ (∏ i, ‖value i (e z i).val‖) * (H 1 * ∏ i, H (xi i)) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hH _) hHeight _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = H 1 ^ m * ∏ i, ‖value i (e z i).val‖ * H (xi i) ^ m := by
      rw [mul_pow, ← Finset.prod_pow, Finset.prod_mul_distrib]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (hH _) _))
        (fun i _ => hFactor i)) (pow_nonneg (hH _) _)

end Langlands.Automorphic
