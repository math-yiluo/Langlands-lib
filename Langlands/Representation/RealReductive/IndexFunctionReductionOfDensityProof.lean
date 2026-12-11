import Langlands.Representation.RealReductive.ComplexTraceCasimir
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.ExteriorCartanInvolution
import Langlands.Representation.RealReductive.GlobalizationGroupLaw
import Langlands.Representation.RealReductive.IndexFunctionReductionOfDensityStatement
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Tactic.Module

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

variable (Hg : HermitianGrading R.harishChandraPair)

private def plusAdjoint (k : R.maximalCompact) : Module.End ℂ Hg.plus :=
  (R.harishChandraPair.ad k).restrict fun _ hx => by
    rw [HermitianGrading.mem_plus_iff] at hx ⊢
    rw [← Hg.ad_element k, ← R.harishChandraPair.ad_lie, hx]

private theorem complexTraceForm_eq_zero_of_eigenvalues
    {a b : ℂ} {X Y : R.complexLieAlgebra}
    (hX : ⁅Hg.element, X⁆ = a • X) (hY : ⁅Hg.element, Y⁆ = b • Y)
    (hab : a + b ≠ 0) : R.complexTraceForm X Y = 0 := by
  have h : R.complexTraceForm ⁅Hg.element, X⁆ Y =
      -R.complexTraceForm X ⁅Hg.element, Y⁆ := by
    rw [← lie_skew Hg.element X, map_neg, LinearMap.neg_apply,
      R.complexTraceForm_invariant X Hg.element Y]
  simp only [hX, hY, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp (by rw [add_mul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_left hab

private theorem eq_zero_of_eigenvector_pairings
    {a : ℂ} {X : R.complexLieAlgebra} (ha : a ≠ 0) (hX : ⁅Hg.element, X⁆ = a • X)
    (hplus : ∀ Y : Hg.plus, R.complexTraceForm X Y = 0)
    (hminus : ∀ Y : Hg.minus, R.complexTraceForm X Y = 0) : X = 0 := by
  have hspan : ⊤ ≤ (R.complexTraceForm X).ker := by
    rw [← Hg.eigenspace_sup]
    refine sup_le (sup_le (fun Y hY => hminus ⟨Y, hY⟩) ?_) (fun Y hY => hplus ⟨Y, hY⟩)
    intro Y hY
    exact complexTraceForm_eq_zero_of_eigenvalues R Hg hX
      (Module.End.mem_eigenspace_iff.mp hY) (by simpa using ha)
  exact R.complexTraceForm_nondegenerate.1 X fun Y => hspan (Submodule.mem_top (x := Y))

private theorem plusMinusPairing_isPerfPair :
    (R.complexTraceForm.compl₁₂ Hg.plus.subtype Hg.minus.subtype).IsPerfPair := by
  let B := R.complexTraceForm.compl₁₂ Hg.plus.subtype Hg.minus.subtype
  have hleft : B.SeparatingLeft := by
    intro X hX
    apply Subtype.ext
    have h : ⁅Hg.element, (X : R.complexLieAlgebra)⁆ = (1 : ℂ) • (X : R.complexLieAlgebra) := by
      simpa only [one_smul] using (Hg.mem_plus_iff.mp X.property)
    refine eq_zero_of_eigenvector_pairings R Hg one_ne_zero h (fun Y => ?_) hX
    exact complexTraceForm_eq_zero_of_eigenvalues R Hg h
      (Module.End.mem_eigenspace_iff.mp Y.property) (by norm_num)
  have hright : B.SeparatingRight := by
    intro Y hY
    apply Subtype.ext
    have h : ⁅Hg.element, (Y : R.complexLieAlgebra)⁆ =
        (-1 : ℂ) • (Y : R.complexLieAlgebra) :=
      Module.End.mem_eigenspace_iff.mp Y.property
    refine eq_zero_of_eigenvector_pairings R Hg (neg_ne_zero.mpr one_ne_zero) h
      (fun X => (R.complexTraceForm_comm Y X).trans (hY X)) (fun X => ?_)
    exact complexTraceForm_eq_zero_of_eigenvalues R Hg h
      (Module.End.mem_eigenspace_iff.mp X.property) (by norm_num)
  exact LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hleft))
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hright))

private theorem pairAdjoint_eq_complexAdjoint (k : R.maximalCompact) (X : R.complexLieAlgebra) :
    R.pairAdjoint k X = R.complexAdjoint (k : G) X := by
  induction X using TensorProduct.inductionOn with
  | tmul z Y => rfl
  | add X Y hX hY => simp only [map_add, hX, hY]

private theorem det_one_sub_plusAdjoint (k : R.maximalCompact) :
    LinearMap.det (1 - plusAdjoint R Hg k) = LinearMap.det (1 - Hg.minusAd k⁻¹) := by
  let B := R.complexTraceForm.compl₁₂ Hg.plus.subtype Hg.minus.subtype
  let : B.IsPerfPair := plusMinusPairing_isPerfPair R Hg
  let e := B.toPerfPair
  let Fplus : Module.End ℂ Hg.plus := 1 - plusAdjoint R Hg k
  let Fminus : Module.End ℂ Hg.minus := 1 - Hg.minusAd k⁻¹
  have hAd (X Y : R.complexLieAlgebra) :
      R.complexTraceForm (R.pairAdjoint k X) Y =
        R.complexTraceForm X (R.pairAdjoint k⁻¹ Y) := by
    have hInv : R.pairAdjoint k (R.pairAdjoint k⁻¹ Y) = Y := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    calc
      R.complexTraceForm (R.pairAdjoint k X) Y =
          R.complexTraceForm (R.pairAdjoint k X) (R.pairAdjoint k (R.pairAdjoint k⁻¹ Y)) := by
        rw [hInv]
      _ = R.complexTraceForm X (R.pairAdjoint k⁻¹ Y) := by
        rw [pairAdjoint_eq_complexAdjoint R k X,
          pairAdjoint_eq_complexAdjoint R k (R.pairAdjoint k⁻¹ Y),
          R.complexTraceForm_complexAdjoint]
  have hconj :
      e.toLinearMap ∘ₗ Fplus ∘ₗ e.symm.toLinearMap = Fminus.dualMap := by
    apply LinearMap.ext
    intro ℓ
    apply LinearMap.ext
    intro Y
    let X := e.symm ℓ
    change (e (Fplus X)) Y = ℓ (Fminus Y)
    have hℓ : e X = ℓ := e.apply_symm_apply ℓ
    rw [← hℓ]
    change R.complexTraceForm ((X : R.complexLieAlgebra) - R.pairAdjoint k X) Y =
      R.complexTraceForm X ((Y : R.complexLieAlgebra) - R.pairAdjoint k⁻¹ Y)
    rw [map_sub, LinearMap.sub_apply, map_sub, hAd]
  change Fplus.det = Fminus.det
  rw [← LinearMap.det_conj Fplus e, hconj, LinearMap.det_dualMap]

private def pProjection : Module.End ℝ R.lieAlgebra :=
  R.pSpace.projection R.realKAlgebra.toSubmodule R.isCompl_realKAlgebra_pSpace.symm

private theorem pProjection_baseChange_apply (X : R.complexLieAlgebra) :
    (pProjection R).baseChange ℂ X = (2⁻¹ : ℂ) • (X - R.complexLieCartan X) := by
  have hreal : pProjection R = (2⁻¹ : ℝ) • (LinearMap.id - R.lieCartan) := by
    apply LinearMap.ext
    intro Y
    let p := pProjection R Y
    let k := R.realKAlgebra.toSubmodule.projection R.pSpace R.isCompl_realKAlgebra_pSpace Y
    have hp : p ∈ R.pSpace :=
      Submodule.projection_apply_mem R.isCompl_realKAlgebra_pSpace.symm Y
    have hk : k ∈ R.realKAlgebra :=
      Submodule.projection_apply_mem R.isCompl_realKAlgebra_pSpace Y
    have hsum : p + k = Y :=
      Submodule.projection_add_projection_eq_self R.isCompl_realKAlgebra_pSpace.symm Y
    have htheta : R.lieCartan Y = -p + k := by
      rw [← hsum, map_add, R.mem_pSpace_iff_lieCartan.mp hp, R.mem_realKAlgebra_iff_lieCartan.mp hk]
    change p = (2⁻¹ : ℝ) • (Y - R.lieCartan Y)
    rw [htheta, ← hsum]
    module
  rw [hreal, LinearMap.baseChange_smul, LinearMap.baseChange_sub, LinearMap.baseChange_id]
  change (2⁻¹ : ℝ) • (X - R.complexLieCartan X) = _
  rw [← IsScalarTower.algebraMap_smul ℂ, map_inv₀, map_ofNat]

private theorem complexLieCartan_eq_self_iff (X : R.complexLieAlgebra) :
    R.complexLieCartan X = X ↔ X ∈ R.kAlgebra := by
  constructor
  · intro h
    obtain ⟨Y, Z, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul X
    have hY : R.lieCartan Y = Y := by
      simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h
    have hZ : R.lieCartan Z = Z := by
      simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) h
    exact R.kAlgebra.add_mem
      (Submodule.tmul_mem_baseChange_of_mem _ (R.mem_realKAlgebra_iff_lieCartan.mpr hY))
      (Submodule.tmul_mem_baseChange_of_mem _ (R.mem_realKAlgebra_iff_lieCartan.mpr hZ))
  · rintro ⟨T, rfl⟩
    induction T using TensorProduct.inductionOn with
    | tmul z Y =>
      rw [LinearMap.baseChange_tmul, R.complexLieCartan_tmul]
      change z ⊗ₜ[ℝ] R.lieCartan (Y : R.lieAlgebra) = z ⊗ₜ[ℝ] (Y : R.lieAlgebra)
      rw [R.mem_realKAlgebra_iff_lieCartan.mp Y.property]
    | add Y Z hY hZ => simp only [map_add, hY, hZ]

private theorem complexLieCartan_eq_neg_of_eigenvector {a : ℂ} {X : R.complexLieAlgebra}
    (ha : a ≠ 0) (hX : ⁅Hg.element, X⁆ = a • X) : R.complexLieCartan X = -X := by
  have hH := (complexLieCartan_eq_self_iff R Hg.element).mpr Hg.element_mem_kAlgebra
  have hXtheta : ⁅Hg.element, R.complexLieCartan X⁆ = a • R.complexLieCartan X := by
    simpa only [R.complexLieCartan.map_lie, map_smul, hH] using congrArg R.complexLieCartan hX
  have hk : R.complexLieCartan X + X ∈ R.kAlgebra :=
    (complexLieCartan_eq_self_iff R _).mp (by
      rw [map_add, R.complexLieCartan_involutive X, add_comm])
  have h := (Hg.mem_kAlgebra_iff _).mp hk
  rw [lie_add, hXtheta, hX, ← smul_add] at h
  exact add_eq_zero_iff_eq_neg.mp ((smul_eq_zero.mp h).resolve_left ha)

private def gradingEquiv : (R.kAlgebra × Hg.plus × Hg.minus) ≃ₗ[ℂ] R.complexLieAlgebra where
  toFun x := (x.1 : R.complexLieAlgebra) + x.2.1 + x.2.2
  invFun X := (⟨Hg.projZero X, Hg.projZero_mem_kAlgebra X⟩,
    ⟨Hg.projPlus X, Hg.projPlus_mem_plus X⟩, ⟨Hg.projMinus X, Hg.projMinus_mem_minus X⟩)
  left_inv := by
    rintro ⟨Y, U, V⟩
    have hY := (Hg.mem_kAlgebra_iff _).mp Y.property
    have hU := Hg.mem_plus_iff.mp U.property
    have hV := Hg.mem_minus_iff.mp V.property
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change Hg.projZero (Y + U + V) = Y
      simp [Hg.projZero_apply, lie_add, lie_neg, hY, hU, hV]
    · change Hg.projPlus (Y + U + V) = U
      simp only [Hg.projPlus_apply, lie_add, lie_neg, hY, hU, hV, lie_zero]
      module
    · change Hg.projMinus (Y + U + V) = V
      simp only [Hg.projMinus_apply, lie_add, lie_neg, hY, hU, hV, lie_zero]
      module
  right_inv := by
    intro X
    change Hg.projZero X + Hg.projPlus X + Hg.projMinus X = X
    rw [Hg.projZero_apply, Hg.projPlus_apply, Hg.projMinus_apply]
    module
  map_add' := by
    rintro ⟨Y, U, V⟩ ⟨Y', U', V'⟩
    change ((Y : R.complexLieAlgebra) + Y') + ((U : R.complexLieAlgebra) + U') +
      ((V : R.complexLieAlgebra) + V') = (Y + U + V) + (Y' + U' + V')
    abel
  map_smul' := by
    rintro a ⟨Y, U, V⟩
    change a • (Y : R.complexLieAlgebra) + a • (U : R.complexLieAlgebra) +
      a • (V : R.complexLieAlgebra) = a • (Y + U + V)
    rw [smul_add, smul_add]

private def orbitalEnd (k : R.maximalCompact) : Module.End ℝ R.lieAlgebra :=
  1 - (R.maximalCompactAdjoint k).toLinearMap ∘ₗ pProjection R

private theorem det_orbitalEnd (k : R.maximalCompact) :
    algebraMap ℝ ℂ (LinearMap.det (orbitalEnd R k)) =
      LinearMap.det (1 - plusAdjoint R Hg k) * LinearMap.det (1 - Hg.minusAd k) := by
  let e := gradingEquiv R Hg
  let Fplus : Module.End ℂ Hg.plus := 1 - plusAdjoint R Hg k
  let Fminus : Module.End ℂ Hg.minus := 1 - Hg.minusAd k
  let F := (1 : Module.End ℂ R.kAlgebra).prodMap (Fplus.prodMap Fminus)
  have hBase :
      (orbitalEnd R k).baseChange ℂ = 1 - R.pairAdjoint k ∘ₗ (pProjection R).baseChange ℂ := by
    rw [orbitalEnd, LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.baseChange_comp]
    rfl
  have hproj {a : ℂ} {X : R.complexLieAlgebra} (ha : a ≠ 0) (hX : ⁅Hg.element, X⁆ = a • X) :
      (pProjection R).baseChange ℂ X = X := by
    rw [pProjection_baseChange_apply R, complexLieCartan_eq_neg_of_eigenvector R Hg ha hX]
    module
  have hconj : (orbitalEnd R k).baseChange ℂ =
      e.toLinearMap ∘ₗ F ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro X
    obtain ⟨⟨Y, U, V⟩, rfl⟩ := e.surjective X
    simp only [hBase, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    have hY : (pProjection R).baseChange ℂ Y = 0 := by
      rw [pProjection_baseChange_apply R, (complexLieCartan_eq_self_iff R Y).mpr Y.property,
        sub_self, smul_zero]
    have hU := hproj one_ne_zero (Module.End.mem_eigenspace_iff.mp U.property)
    have hV := hproj (neg_ne_zero.mpr one_ne_zero) (Module.End.mem_eigenspace_iff.mp V.property)
    change ((Y : R.complexLieAlgebra) + U + V) -
        R.pairAdjoint k ((pProjection R).baseChange ℂ (Y + U + V)) =
      (Y : R.complexLieAlgebra) + ((U : R.complexLieAlgebra) - R.pairAdjoint k U) +
        ((V : R.complexLieAlgebra) - R.pairAdjoint k V)
    simp only [map_add, hY, hU, hV, zero_add]
    abel
  change algebraMap ℝ ℂ (orbitalEnd R k).det = Fplus.det * Fminus.det
  rw [← LinearMap.det_baseChange, hconj, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_prodMap, map_one, one_mul]

private theorem eq_zero_of_fixed_p (hzero : R.zeroGroup = ⊤) (k : R.maximalCompact)
    (hk : R.IsEllipticRegular (k : G)) (X : R.lieAlgebra) (hX : X ∈ R.pSpace)
    (hfix : R.maximalCompactAdjoint k X = X) : X = 0 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  by_contra hn
  have hnorm : 0 < ‖(X : 𝔸)‖ := norm_pos_iff.mpr (fun h => hn (Subtype.ext h))
  let p (g : G) : R.pSpace := ((GlobalizationGroupLaw.cartanHomeomorph R).symm g).2
  let normP (g : G) : ℝ := ‖((p g : R.lieAlgebra) : 𝔸)‖
  have hcont : Continuous normP :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_snd.comp (GlobalizationGroupLaw.cartanHomeomorph R).symm.continuous))).norm
  obtain ⟨C, hC⟩ := (hk.2.image hcont).bddAbove
  let t : ℝ := (max C 0 + 1) / ‖(X : 𝔸)‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hnorm.le
  let Y : R.pSpace := ⟨t • X, R.pSpace.smul_mem t hX⟩
  have hcartan : GlobalizationGroupLaw.cartanHomeomorph R (1, Y) = R.exp (t • X) := by
    rw [GlobalizationGroupLaw.cartanHomeomorph_apply]
    exact one_mul _
  have hcoord : p (R.exp (t • X)) = Y := by
    rw [← hcartan]
    exact congrArg Prod.snd ((GlobalizationGroupLaw.cartanHomeomorph R).symm_apply_apply (1, Y))
  have he : R.exp (t • X) ∈ Subgroup.centralizer ({(k : G)} : Set G) ⊓ R.zeroGroup := by
    refine ⟨Subgroup.mem_centralizer_iff.mpr ?_, hzero ▸ Subgroup.mem_top _⟩
    intro g hg
    rw [Set.mem_singleton_iff.mp hg, ← mul_inv_eq_iff_eq_mul, ← R.exp_adjoint_eq, map_smul]
    change R.exp (t • R.maximalCompactAdjoint k X) = R.exp (t • X)
    rw [hfix]
  have hle : normP (R.exp (t • X)) ≤ C := hC ⟨_, he, rfl⟩
  change ‖((p (R.exp (t • X)) : R.lieAlgebra) : 𝔸)‖ ≤ C at hle
  rw [hcoord] at hle
  change ‖t • (X : 𝔸)‖ ≤ C at hle
  rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hnorm.ne'] at hle
  linarith [le_max_left C 0]

private theorem det_orbitalEnd_ne_zero (hzero : R.zeroGroup = ⊤) (k : R.maximalCompact)
    (hk : R.IsEllipticRegular (k : G)) : (orbitalEnd R k).det ≠ 0 := by
  intro hdet
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet
  rw [Submodule.eq_bot_iff]
  intro X hx
  have hX : X = R.maximalCompactAdjoint k (pProjection R X) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  have hp : X ∈ R.pSpace := by
    rw [hX]
    exact InfinitesimalBound.maximalCompactAdjoint_mem_pSpace k (Submodule.projection_apply_mem _ X)
  have hproj : pProjection R X = X := Submodule.projection_apply_of_mem_left _ hp
  exact eq_zero_of_fixed_p R hzero k hk X hp (by simpa only [hproj] using hX.symm)

/-- The index density properties give the reduction of the index function to trace identities. -/
theorem indexFunctionReductionOfDensity :
    IndexFunctionReductionOfDensityStatement.{u, v, w, w₂} R := by
  intro hdensity htrace hexists horb hell hR hconn hzero Hg E _ _ _ σK σ hσ μ hμ W hW
  obtain ⟨f, hsmooth, hcompact, hsupport, hfinite, hftrace⟩ :=
    hexists hR hconn hzero Hg E σK σ hσ μ hμ W hW
  obtain ⟨hformula, hcont, hcentral, hKfinite⟩ := hdensity Hg E σK
  obtain ⟨hvanish, horbital⟩ :=
    horb hR hconn hzero (hell ⟨Hg⟩) (R.indexDensity Hg σK) (hcont hσ.1) hcentral hKfinite
      μ hμ f hsmooth hcompact hfinite (by
        intro V hV ρ dπ h hlength
        exact ⟨(Hg.dolbeaultIndex ρ dπ σK σ : ℂ), (htrace Hg E σK σ hσ V hV ρ dπ h).2,
          hftrace V hV ρ dπ h hlength⟩)
  refine ⟨f, hsmooth, hcompact, hsupport, hfinite, hftrace, hvanish, ?_⟩
  intro γ k hkγ hγ m
  have hk : R.IsEllipticRegular (k : G) := hkγ ▸ hγ
  let dPlus := LinearMap.det (1 - plusAdjoint R Hg k)
  let dMinus := LinearMap.det (1 - Hg.minusAd k)
  let mass := (m.centralizer Set.univ).toReal
  let O := orbitalIntegralOn m (fun x : R.zeroGroup => f x)
  let tr := LinearMap.trace ℂ E (σK k⁻¹)
  have hD : Complex.ofReal (orbitalEnd R k).det = dPlus * dMinus := det_orbitalEnd R Hg k
  have hne : dPlus ≠ 0 := by
    have hdet := det_orbitalEnd_ne_zero R hzero k hk
    intro hz
    apply hdet
    apply Complex.ofReal_injective
    rw [hD, hz, zero_mul, Complex.ofReal_zero]
  have hφ : R.indexDensity Hg σK k = tr * dPlus :=
    (hformula k).trans (congrArg (fun z : ℂ => tr * z) (det_one_sub_plusAdjoint R Hg k).symm)
  have h : Complex.ofReal (mass * (orbitalEnd R k).det) * O = R.indexDensity Hg σK k :=
    horbital γ k hkγ hγ m
  change (mass : ℂ) * dMinus * O = tr
  apply mul_right_cancel₀ hne
  calc
    ((mass : ℂ) * dMinus * O) * dPlus = ((mass : ℂ) * (dPlus * dMinus)) * O := by ac_rfl
    _ = R.indexDensity Hg σK k := by rw [← hD, ← Complex.ofReal_mul, h]
    _ = tr * dPlus := hφ

end Langlands.RealReductive
