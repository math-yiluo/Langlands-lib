import Langlands.Global.AdelicSliceOperatorAutomorphy
import Langlands.Global.AdelicLeviCentreSliceLeftCovariance
import Langlands.Global.AdelicParabolicSliceAutomorphyReduction
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.Global.AdelicIntertwiningAutomorphyReduction

/-! # Automorphy under the left-increment action of the Levi centre -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {d e : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hsmoothM : SmoothOfRelativeDimension e M.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (hcalcM : AdelicDifferentialCommutator F M hsmoothM) (j : M ⟶ G)

local notation "A" => AdelicGroupPoints F G
local notation "Mₐ" => AdelicGroupPoints F M
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "jA" => map F M G j
local notation "j∞" => (jA).toMonoidHom.comp (ofInfinite F M).toMonoidHom
local notation "SG" => InfinitePlotSmoothFunctions F G
local notation "SM" => InfinitePlotSmoothFunctions F M
local notation "D" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "DLevi" => plotSmoothEnvelopingAction F M hsmoothM hcalcM
local notation "L" => plotSmoothLeftIncrementAction hsmooth hsmoothM hcalcM j
local notation "Z" => AdelicEnvelopingCenter F M hsmoothM

/-- The given pointwise Levi-centre derivative is the evaluation of the
left-increment operator on each infinite slice. -/
theorem HasLeviCentreLeftAction.eq_adelicSliceOperatorValue
    {z : Z} {φ dφ : A → ℂ} (h : HasLeviCentreLeftAction hsmoothM hcalcM j∞ z φ dφ)
    (hφ : IsAdelicSmoothFunction F G φ) :
    dφ = adelicSliceOperatorValue hφ (L z.val) := by
  funext x
  obtain ⟨hx, hval⟩ := h x
  let a := infinite F G x
  let b := finite F G x
  let s := adelicSmoothSlice hφ b
  have hsection : (⟨fun m => φ (j∞ m * x), hx⟩ : SM) = plotSmoothPullback j (plotSmoothRightTranslation a s) := by
    apply Subtype.ext
    funext y
    change φ (jA (ofInfinite F M y) * x) =
      φ (pair F G (M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) y * a) b)
    rw [map_ofInfinite j y, ofInfinite_eq_pair]
    conv_lhs => rw [← pair_projections F G x]
    rw [AdelicGroupPoints.pair_mul, one_mul]
  change dφ x = (DLevi z.val ⟨_, hx⟩).val 1 at hval
  rw [hsection] at hval
  exact hval

set_option maxHeartbeats 3650000 in
/-- On a translated Levi, the centre derivative is the ambient right
derivative by the pushforward operator conjugated by the fixed translating
point. The operator is independent of the point inside this slice. -/
theorem HasLeviCentreLeftAction.rightEnveloping_on_slice
    {z : Z} {φ dφ : A → ℂ} (h : HasLeviCentreLeftAction hsmoothM hcalcM j∞ z φ dφ)
    (hM : IsConnectedReductive M) (hφ : IsAdelicSmoothFunction F G φ) (x : A) (m : Mₐ) :
    let b := adelicEnvelopingConjugation F G hsmooth (infinite F G x)⁻¹
      (pointEnvelopingMap F hsmoothM hsmooth j z.val)
    dφ (jA m * x) = adelicSliceOperatorValue hφ (D b) (jA m * x) := by
  intro b
  let u := infinite F M m
  let v := finite F M m
  let a := infinite F G x
  let k := M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))
  let l := M.affinePointsTarget j (CommAlgCat.of F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
  let x₀ := jA (ofFinite F M v) * x
  let s := adelicSmoothSlice hφ (l v * finite F G x)
  have hx (y : M∞) : j∞ y * x₀ = pair F G (k y * a) (l v * finite F G x) := by
    change jA (ofInfinite F M y) * (jA (ofFinite F M v) * x) = _
    rw [← mul_assoc, ← map_mul, ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul,
      mul_one, one_mul, Langlands.Automorphic.GroupSchemeFunctions.map_pair]
    conv_lhs => rw [← pair_projections F G x]
    rw [AdelicGroupPoints.pair_mul]
  have hu : jA m * x = j∞ u * x₀ := by
    rw [hx]
    conv_lhs => rw [← pair_projections F M m, Langlands.Automorphic.GroupSchemeFunctions.map_pair, ← pair_projections F G x]
    rw [AdelicGroupPoints.pair_mul]
  obtain ⟨hx₀, _⟩ := h x₀
  have he : (⟨fun y => φ (j∞ y * x₀), hx₀⟩ : SM) = plotSmoothPullback j (plotSmoothRightTranslation a s) := by
    apply Subtype.ext
    funext y
    exact congrArg φ (hx y)
  have hv := h.slice hM x₀ u hx₀
  change dφ (j∞ u * x₀) = (DLevi z.val ⟨_, hx₀⟩).val u at hv
  rw [he, ← hu] at hv
  have hpb := congrArg (fun T : SG →ₗ[ℂ] SM => (T (plotSmoothRightTranslation a s)).val u)
    (plotSmoothPullback_envelopingAction hsmoothM hsmooth hcalcM hcalc j z.val)
  have hc := plotSmoothRightTranslation_envelopingAction hsmooth hcalc a b
  have hc' : (plotSmoothRightTranslation a ∘ₗ D b) =
      D (pointEnvelopingMap F hsmoothM hsmooth j z.val) ∘ₗ plotSmoothRightTranslation a := by
    simpa only [b, a, adelicEnvelopingConjugation_apply_inv] using hc
  have hc'' := congrArg (fun T : SG →ₗ[ℂ] SG => (T s).val (k u)) hc'
  calc
    _ = _ := hv
    _ = (D (pointEnvelopingMap F hsmoothM hsmooth j z.val) (plotSmoothRightTranslation a s)).val (k u) :=
      hpb.symm
    _ = (D b s).val (k u * a) := hc''.symm
    _ = _ := by
      rw [hu, hx, adelicSliceOperatorValue_pair]

/-- On a translated Levi the ordinary right differential intertwines
with the ambient pushforward conjugated by the translating point. -/
theorem adelicSliceOperatorValue_translatedLeviRestriction
    (φ : A → ℂ) (hφ : IsAdelicSmoothFunction F G φ) (x : A)
    (hf : IsAdelicSmoothFunction F M (fun m => φ (jA m * x)))
    (a : AdelicEnvelopingAlgebra F M hsmoothM) (m : Mₐ) :
    adelicSliceOperatorValue hf (DLevi a) m =
      adelicSliceOperatorValue hφ
        (D (adelicEnvelopingConjugation F G hsmooth (infinite F G x)⁻¹
          (pointEnvelopingMap F hsmoothM hsmooth j a))) (jA m * x) := by
  let k := infinite F G x
  let u := infinite F M m
  let v := finite F M m
  let jI := M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))
  let jF := M.affinePointsTarget j (CommAlgCat.of F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
  let b := jF v * finite F G x
  let s := adelicSmoothSlice hφ b
  have hp (y : M∞) : jA (pair F M y v) * x = pair F G (jI y * k) b := by
    rw [Langlands.Automorphic.GroupSchemeFunctions.map_pair]
    conv_lhs => rw [← pair_projections F G x]
    rw [AdelicGroupPoints.pair_mul]
  have he : adelicSmoothSlice hf v = plotSmoothPullback j (plotSmoothRightTranslation k s) := by
    apply Subtype.ext
    funext y
    exact congrArg φ (hp y)
  let b₀ := pointEnvelopingMap F hsmoothM hsmooth j a
  let b₁ := adelicEnvelopingConjugation F G hsmooth k⁻¹ b₀
  have hpb := congrArg (fun T : SG →ₗ[ℂ] SM => (T (plotSmoothRightTranslation k s)).val u)
    (plotSmoothPullback_envelopingAction hsmoothM hsmooth hcalcM hcalc j a)
  have hc := plotSmoothRightTranslation_envelopingAction hsmooth hcalc k b₁
  have hc' : plotSmoothRightTranslation k ∘ₗ D b₁ = D b₀ ∘ₗ plotSmoothRightTranslation k := by
    simpa only [b₁, adelicEnvelopingConjugation_apply_inv] using hc
  have hc'' := congrArg (fun T : SG →ₗ[ℂ] SG => (T s).val (jI u)) hc'
  change adelicSliceOperatorValue hf (DLevi a) m = adelicSliceOperatorValue hφ (D b₁) (jA m * x)
  rw [← pair_projections F M m, hp, adelicSliceOperatorValue_pair, adelicSliceOperatorValue_pair, he]
  exact hpb.symm.trans hc''.symm

section Parabolic

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
    [IsAffine (fam.M J).X.left]
    {dM N : ℕ} (hsM : SmoothOfRelativeDimension dM (fam.M J).X.hom)
    (coefM : AdelicDifferentialCommutator F (fam.M J) hsM)
    (rho : MatrixRepresentation G (Fin N)) {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsMaximalCompactSubgroup F G K) (hKJ : IsIwasawaCompact (fam.p J) K)
    (hrho : IsClosedSubgroup rho)

local notation "jJ" => fam.l J ≫ fam.p J
local notation "ι" => map F (fam.M J) G jJ
local notation "ιU" => map F (fam.U J) G (fam.iU J ≫ fam.p J)
local notation "Γ" => parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "form" => IsAutomorphicFunctionOn F G hsmooth hcalc Γ Kinf rho

include hK hKJ hrho in
set_option maxHeartbeats 5800000 in
/-- Left-increment differentiation by the Levi centre preserves
automorphy on the same induced quotient. -/
theorem IsAutomorphicFunctionOn.leviCentreLeftAction
    (hG : IsConnectedReductive G)
    {z : AdelicEnvelopingCenter F (fam.M J) hsM} {φ dφ : A → ℂ}
    (hφ : form φ)
    (hact : HasLeviCentreLeftAction hsM coefM ((ι).toMonoidHom.comp (ofInfinite F _).toMonoidHom) z φ dφ) :
    form dφ := by
  let hL := (fam.isCompatible J).levi.isConnectedReductive
  let sf := hφ.2.1
  let op := plotSmoothLeftIncrementAction hsmooth hsM coefM jJ z.val
  have hv : dφ = adelicSliceOperatorValue sf op :=
    HasLeviCentreLeftAction.eq_adelicSliceOperatorValue hsmooth hsM coefM jJ hact sf
  have hU : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p J) (fam.iU J)) dφ := by
    refine hact.invariant_mul _ ?_ (fun a ha x => hφ.1 a (Subgroup.mem_sup_left ha) x)
    rintro a _ ⟨u, rfl⟩
    let m := ofInfinite F (fam.M J) a
    obtain ⟨v, h⟩ := ParabolicSliceAutomorphy.exists_levi_mul_radical_eq (fam := fam) (J := J) m u
    refine ⟨v, ?_⟩
    change ιU v = ι m * ιU u * (ι m)⁻¹
    rw [h, mul_assoc, mul_inv_cancel, mul_one]
  have hR : IsLeftInvariantUnder F G (parabolicLeviRationalImage F (fam.p J) (fam.l J)) dφ := by
    rintro _ ⟨rQ, rfl⟩ x
    have hmem : (ι).toMonoidHom (rational F (fam.M J) rQ) ∈ Γ :=
      Subgroup.mem_sup_right ⟨rQ, rfl⟩
    have hinv : ∀ y : A, φ ((ι).toMonoidHom (rational F (fam.M J) rQ) * y) = 1 * φ y := by
      intro y
      rw [one_mul]
      exact hφ.1 _ hmem y
    have h := hact.levi_mul (j := (ι).toMonoidHom) hL (rational F (fam.M J) rQ) 1 hinv x
    rw [one_mul] at h
    exact h
  refine ⟨isLeftInvariantUnder_sup hU hR, hv.symm ▸ isAdelicSmoothFunction_adelicSliceOperatorValue hsmooth sf op, ?_, ?_, ?_⟩
  · rw [hv]
    refine isInfiniteSubgroupFiniteFunction_adelicSliceOperatorValue sf Kinf hφ.2.2.1
      op (fun _ : Unit => op) (fun _ _ => 1) (fun k b => ?_)
    simp only [Fintype.sum_unique, one_smul]
    exact (plotSmoothLeftIncrementAction_rightTranslation hsmooth hsM coefM jJ z.val (adelicSmoothSlice sf b) k.val).symm
  · rw [hv]
    exact isCenterFiniteFunction_adelicSliceOperatorValue hsmooth hcalc sf op
      (fun a => plotSmoothLeftIncrementAction_commute hsmooth hsM hcalc coefM jJ z.val a.val) hφ.2.2.2.1
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · let : Subsingleton A := subsingleton_adelicGroupPoints_of_closed_zeroMatrix rho hrho
      refine ⟨‖dφ 1‖ + 1, by positivity, 0, fun x => ?_⟩
      rw [Subsingleton.elim x 1, Real.rpow_zero, mul_one]
      linarith
    obtain ⟨r, hr⟩ := automorphicFunctionUniformGrowth F G Γ Kinf rho hsmooth hcalc
      hG hrho (hK.isMaximalCompact_comap_ofInfinite) hN φ hφ
    let a := pointEnvelopingMap F hsM hsmooth jJ z.val
    obtain ⟨I, hI, c, u, hc, hcu⟩ := adelicEnvelopingConjugation_expansion F G hsmooth a
    let := hI
    choose B hB hb using fun i => hr (u i)
    have hC (i : I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : K, ‖c i (infinite F G k.val)⁻¹‖ ≤ C := by
      let g (x : A) := ‖c i (infinite F G x)⁻¹‖
      have hg : Continuous g := ((hc i).comp (continuous_inv.comp (infinite F G).continuous)).norm
      obtain ⟨C₀, hC₀⟩ := hK.1.exists_bound_of_continuousOn (f := g) hg.continuousOn
      refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
      intro k
      have h₁ : ‖g k.val‖ ≤ C₀ := hC₀ k.val k.property
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h₁
      exact h₁.trans (le_max_left _ _)
    choose C hC hCk using hC
    let Btot := ∑ i, C i * B i
    have hBtot : 0 ≤ Btot := Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hB i).le
    refine ⟨Btot + 1, by positivity, r, fun x => ?_⟩
    obtain ⟨n, m, k, hk⟩ := ParabolicSliceAutomorphy.exists_radical_levi_compact (fam := fam) (J := J) hKJ x
    let y := ι m * k.val
    let A₀ := adelicEnvelopingConjugation F G hsmooth (infinite F G k.val)⁻¹ a
    have hu : dφ x = adelicSliceOperatorValue sf (D A₀) y := by
      have h₁ : dφ x = dφ y := by
        rw [hk]
        exact hU _ ⟨n, rfl⟩ y
      rw [h₁]
      exact HasLeviCentreLeftAction.rightEnveloping_on_slice hsmooth hsM hcalc coefM jJ
        hact hL sf k.val m
    have hua : adelicSliceOperatorValue sf (D A₀) x = adelicSliceOperatorValue sf (D A₀) y := by
      rw [hk]
      simpa only [one_mul] using adelicSliceOperatorValue_leftCovariance sf (D A₀)
        (fun g v => plotSmoothEnvelopingAction_leftTranslation hcalc g A₀ v)
        (ιU n) 1 (fun t => by rw [one_mul]; exact hφ.1 _ (Subgroup.mem_sup_left ⟨n, rfl⟩) t) y
    rw [hu, ← hua]
    let E : AdelicEnvelopingAlgebra F G hsmooth →ₗ[ℂ] ℂ :=
      (LinearMap.proj (infinite F G x)).comp ((SG).subtype.comp
        ((LinearMap.applyₗ (adelicSmoothSlice sf (finite F G x))).comp (D).toLinearMap))
    have hEx (i : I) : ‖E (u i)‖ ≤ B i * adelicSourceNorm F G rho x ^ r := by
      simpa only [E, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
        LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply, pair_projections, adelicSmoothSlice] using hb i (finite F G x)
        (sf.2.1 (finite F G x)) (infinite F G x)
    change ‖E A₀‖ ≤ _
    rw [show A₀ = _ from hcu (infinite F G k.val)⁻¹, map_sum]
    calc
      _ ≤ ∑ i, ‖E (c i (infinite F G k.val)⁻¹ • u i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, C i * (B i * adelicSourceNorm F G rho x ^ r) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul (hCk i k) (hEx i) (norm_nonneg _) (hC i)
      _ = Btot * adelicSourceNorm F G rho x ^ r := by simp only [Btot, Finset.sum_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg (adelicSourceNorm_pos F G rho hN x).le _)

end Parabolic

end Langlands.Global
