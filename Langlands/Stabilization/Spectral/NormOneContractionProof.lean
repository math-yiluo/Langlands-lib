import Langlands.Stabilization.Spectral.NormOneContraction
import Langlands.Stabilization.Spectral.SplitTraceProof
import Langlands.Global.AdelicSplitCentreTangentDecomposition
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.Global.InfiniteAdelicLeviWeightBasis

/-! # Contraction after removing the split centre -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete Langlands.Geometry.Manifold

namespace Langlands.Stabilization.Spectral

/-- Transfer a projection across a signed frame expansion. The indices with
negative sign contribute equally on both sides, so the signs can be dropped. -/
private theorem contract_projection {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : V → V → ℝ) (Z : V →ₗ[ℝ] V) (hsym : ∀ x y, B (Z x) y = B (Z y) x)
    (hZ : ∀ x, Z (Z x) = Z x) {n : ℕ} (X : Fin n → V) (J : Finset (Fin n))
    (hJ : ∀ i ∈ J, Z (X i) = X i)
    (hframe : ∀ Y, (∑ i, ((if i ∈ J then -1 else 1) * B Y (X i)) • X i) = Y)
    (D : V →ₗ[ℝ] ℝ) (E : V →ₗ[ℝ] ℂ) :
    (∑ i, Complex.ofReal (D (Z (X i))) * E (Z (X i))) =
      ∑ i, Complex.ofReal (D (X i)) * E (Z (X i)) := by
  let s (i : Fin n) : ℝ := if i ∈ J then -1 else 1
  have hD (i) : (D (Z (X i)) : ℂ) =
      ∑ j, (s j : ℂ) * (B (Z (X i)) (X j) : ℂ) * (D (X j) : ℂ) := by
    have h := congrArg D (hframe (Z (X i)))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← h, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, s]
  have hE (j) : E (Z (X j)) =
      ∑ i, (s i : ℂ) * (B (Z (X j)) (X i) : ℂ) * E (Z (X i)) := by
    have h := congrArg (E.comp Z) (hframe (Z (X j)))
    simp only [map_sum, map_smul, LinearMap.comp_apply, hZ, Complex.real_smul,
      Complex.ofReal_mul] at h
    exact h.symm
  have hsigned : (∑ i, (s i : ℂ) * ((D (Z (X i)) : ℂ) * E (Z (X i)))) =
      ∑ j, (s j : ℂ) * ((D (X j) : ℂ) * E (Z (X j))) := by
    conv_lhs => enter [2, i]; rw [hD i, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hE j, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym (X i) (X j)]
    ring
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr at hsigned
  rw [← Finset.sum_sub_distrib] at hsigned
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsigned
  by_cases hi : i ∈ J
  · rw [hJ i hi, sub_self, sub_self]
  · simp [s, hi]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)
  (ρ : MatrixRepresentation G (Fin N))

omit [IsAffineHom G.X.hom] in
private theorem projection_central (a : AdelicGroupPoints F G)
    (ha : a ∈ canonicalSubgroup F G) : normOneEnd hG a = 1 := by
  obtain ⟨x, hx⟩ := (positiveCentreEquiv F G hG).surjective ⟨a, ha⟩
  have he : intrinsicNormOneDecomposition F G hG (x, 1) = a := by
    rw [intrinsicNormOneDecomposition_apply, Subgroup.coe_one, mul_one]
    exact congrArg Subtype.val hx
  change ((intrinsicNormOneDecomposition F G hG).symm a).2.val = 1
  rw [← he, ContinuousMulEquiv.symm_apply_apply]
  rfl

private theorem conjugation_deriv {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group H] [TopologicalSpace H] [ChartedSpace V H] [LieGroup 𝓘(ℝ, V) ∞ H]
    (p : H → H) (h1 : p 1 = 1) (hp : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ p) (k : H)
    (he : ∀ x, p (MulAut.conj k x) = MulAut.conj k (p x)) (Y : V) :
    let I := 𝓘(ℝ, V)
    mfderiv I I p 1 (groupTangentConjugation I k Y) =
      groupTangentConjugation I k (mfderiv I I p 1 Y) := by
  intro I
  let C := fun x : H => k * x * k⁻¹
  have hC : ContMDiff I I ∞ C := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have heq : p ∘ C = C ∘ p := by funext x; exact he x
  exact (mfderiv_comp_apply_of_eq' (hp.mdifferentiableAt (by simp))
    (hC.mdifferentiableAt (by simp)) (show C 1 = 1 by simp [C]) Y).symm.trans
      ((congrArg (fun f : H → H => (mfderiv I I f 1 Y : V)) heq).trans
        (mfderiv_comp_apply_of_eq' (hC.mdifferentiableAt (by simp))
          (hp.mdifferentiableAt (by simp)) h1 Y))

omit [IsAffineHom G.X.hom] in
private theorem projection_conj (k x : InfiniteAdelicGroupPoints F G) :
    normOneInf hG (MulAut.conj k x) = MulAut.conj k (normOneInf hG x) := by
  rw [MulAut.conj_apply, MulAut.conj_apply]
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hG (ofInfinite F G k)
  have hk : k = infinite F G a.val * normOneInf hG k := by
    have h := congrArg (infinite F G) ha
    rw [infinite_ofInfinite, map_mul] at h
    exact h
  have hcomm (y : InfiniteAdelicGroupPoints F G) : y * infinite F G a.val = infinite F G a.val * y := by
    have h := congrArg (infinite F G) (Subgroup.mem_center_iff.mp
      (canonicalSubgroup_le_center F G a.property) (ofInfinite F G y))
    rwa [map_mul, map_mul, infinite_ofInfinite] at h
  rw [map_mul, map_mul, map_inv]
  generalize hx : normOneInf hG k = p at hk ⊢
  rw [hk, mul_inv_rev, mul_assoc (infinite F G a.val), ← mul_assoc _ _ (infinite F G a.val)⁻¹,
    mul_assoc (infinite F G a.val), ← hcomm, mul_inv_cancel_right]

omit [LocallyOfFiniteType G.X.hom] in
private theorem pairing_add (x y z : smoothModel F d) :
    weightedTangentPairing hs ρ (x + y) z =
      weightedTangentPairing hs ρ x z + weightedTangentPairing hs ρ y z := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := realAlgebra F
  have ha : adelicTangentMatrix F hs ρ (x + y) =
      adelicTangentMatrix F hs ρ x + adelicTangentMatrix F hs ρ y := by
    unfold adelicTangentMatrix
    rw [← map_add]
    exact congrArg (ρ.kernelDifferential (InfiniteAdeleRing F))
      (congrArg Additive.ofMul (tangentKernel_add F hs x y))
  unfold weightedTangentPairing
  rw [ha, add_mul, Matrix.trace_add, map_add]

set_option maxHeartbeats 1600000 in
omit [IsAffineHom G.X.hom] in
private theorem projected_conjugation (k : InfiniteAdelicGroupPoints F G) (Y : smoothModel F d) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    let Ad := groupTangentConjugation 𝓘(ℝ, smoothModel F d) k
    normOneTangent hs hG (Ad Y) = Ad (normOneTangent hs hG Y) := by
  intro Ad
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  have hp := (normOneInf_smooth hs hG).1
  exact conjugation_deriv (V := smoothModel F d) (H := InfiniteAdelicGroupPoints F G)
    (normOneInf hG) (map_one _) hp k (projection_conj hG k) Y

omit [IsAffineHom G.X.hom] in
private theorem projection_normOne (a : InfiniteAdelicGroupPoints F G)
    (ha : a ∈ Langlands.Automorphic.GroupSchemeFunctions.infiniteNormOneSubgroup F G) :
    normOneInf hG a = a := by
  let x : normOneSubgroup F G := ⟨ofInfinite F G a, ha⟩
  have h : normOneEnd hG (ofInfinite F G a) = ofInfinite F G a :=
    congrArg Subtype.val (canonicalNormOneProjection_coe hG x)
  change infinite F G (normOneEnd hG (ofInfinite F G a)) = a
  rw [h, infinite_ofInfinite]

omit [IsAffineHom G.X.hom] in
private theorem projection_central_inf (a : InfiniteAdelicGroupPoints F G)
    (ha : ofInfinite F G a ∈ canonicalSubgroup F G) : normOneInf hG a = 1 := by
  change infinite F G (normOneEnd hG (ofInfinite F G a)) = 1
  rw [projection_central hG _ ha, map_one]

private theorem curve_chain {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [ChartedSpace V H] (p : H → H) (a : H) (c : ℝ → H) :
    let I := 𝓘(ℝ, V)
    ContMDiff I I ∞ p → ContMDiff 𝓘(ℝ) I ∞ c → c 0 = a →
    @Eq V (mfderiv I I p a (mfderiv 𝓘(ℝ) I c 0 1)) (mfderiv 𝓘(ℝ) I (p ∘ c) 0 1) := by
  intro I hp hc h0
  exact (mfderiv_comp_apply_of_eq' (hp.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) h0 1).symm

set_option maxHeartbeats 1000000 in
omit [IsAffineHom G.X.hom] in
private theorem projection_curve (c : ℝ → InfiniteAdelicGroupPoints F G) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    let I := 𝓘(ℝ, smoothModel F d)
    ContMDiff 𝓘(ℝ) I ∞ c → c 0 = 1 →
    normOneTangent hs hG (mfderiv 𝓘(ℝ) I c 0 1) = mfderiv 𝓘(ℝ) I (normOneInf hG ∘ c) 0 1 := by
  intro I hc h0
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  unfold normOneTangent
  exact curve_chain (V := smoothModel F d) (normOneInf hG) 1 c (normOneInf_smooth hs hG).1 hc h0

set_option maxHeartbeats 1600000 in
omit [IsAffineHom G.X.hom] in
private theorem projected_fixed (hρ : IsClosedSubgroup ρ) (Y : smoothModel F d)
    (hY : NormOneDirection hs Y) : normOneTangent hs hG Y = Y := by
  obtain ⟨c, hc, h0, _, hvel, hmem⟩ := normOneTangentFlow F G ρ hs hρ Y hY
  have he : normOneInf hG ∘ c = c := by
    funext t
    exact projection_normOne hG (c t) (hmem t)
  rw [← hvel, projection_curve hs hG c hc h0, he]

set_option maxHeartbeats 1600000 in
private theorem projected_pairing (hρ : IsClosedSubgroup ρ) (X W : smoothModel F d)
    (hW : NormOneDirection hs W) : weightedTangentPairing hs ρ (normOneTangent hs hG X) W =
      weightedTangentPairing hs ρ X W := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let I := 𝓘(ℝ, smoothModel F d)
  let P : smoothModel F d →ₗ[ℝ] smoothModel F d :=
    (mfderiv I I (normOneInf hG) 1).toLinearMap
  change weightedTangentPairing hs ρ (P X) W = _
  have hfix (x) (hx : NormOneDirection hs x) : P x = x := projected_fixed hs hG ρ hρ x hx
  obtain ⟨Y, c, hY, hc, h0, _, hmem, hX⟩ :=
    splitCentreTangentDecomposition hG ρ hs hρ X
  have he : normOneInf hG ∘ c = fun _ => 1 := by
    funext t
    exact projection_central_inf hG _ (hmem t)
  have hC := isSplitComponent_canonicalComponent F G
  have hzero := (splitTrace (canonicalComponent F G) hC.1.1.1
    hC.isCentralSplitTorus.isCentral hs ρ hρ c hc h0 (fun t => by
      rw [← canonicalSubgroup_eq_imageSubgroup]
      exact hmem t)).1 W hW
  let T : smoothModel F d := mfderiv 𝓘(ℝ) I c 0 1
  change X = Y + T at hX
  have hk : P T = 0 := by
    change normOneTangent hs hG _ = _
    rw [projection_curve hs hG c hc h0, he, mfderiv_const]
    rfl
  rw [hX, map_add, hfix Y hY, hk, add_zero]
  exact ((pairing_add hs ρ Y _ W).trans ((congrArg (_ + ·) hzero).trans (add_zero _))).symm

set_option maxHeartbeats 1800000 in
/-- The norm-one tangent projection fixes norm-one directions, commutes with
conjugation and is self-adjoint for the weighted trace pairing. In the frame
contraction the projection on the complex-valued factor alone suffices. -/
theorem normOneContraction : NormOneContractionStatement := by
  intro F _ _ G _ _ _ d N hs hG ρ hρ Z B Ad
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let I := 𝓘(ℝ, smoothModel F d)
  let P : smoothModel F d →ₗ[ℝ] smoothModel F d :=
    (mfderiv I I (normOneInf hG) 1).toLinearMap
  have hfix (x) (hx : NormOneDirection hs x) : P x = x := projected_fixed hs hG ρ hρ x hx
  have horth (X W : smoothModel F d) (hW : NormOneDirection hs W) : B (P X) W = B X W :=
    projected_pairing hs hG ρ hρ X W hW
  refine ⟨hfix, fun k Y => projected_conjugation hs hG k Y, ?_⟩
  have hsym (X Y) : B X Y = B Y X := by
    unfold B weightedTangentPairing
    rw [Matrix.trace_mul_comm]
  have hadj (X Y) : B (P X) Y = B X (P Y) := by
    rw [hsym, ← horth Y (P X) (normOneTangent_direction hs hG X), hsym,
      horth X (P Y) (normOneTangent_direction hs hG Y)]
  refine ⟨hadj, ?_⟩
  intro n X J hJ
  exact contract_projection B P (fun x y => (hadj x y).trans (hsym _ _))
    (fun x => hfix _ (normOneTangent_direction hs hG x)) X J
    (fun i hi => hfix _ (hJ i hi))

end Langlands.Stabilization.Spectral
