import Langlands.Stabilization.Elliptic.AdmissibleElliptic
import Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps
import Langlands.Stabilization.Elliptic.DualModelCentreProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferReduction
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLiftProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Mathlib.Algebra.Category.Grp.Injective

/-! # Ellipticity transported by a rational admissible isomorphism of tori -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Langlands.Stabilization.Elliptic.AdmissibleElliptic

set_option maxHeartbeats 1000000 in
/-- Kottwitz (1986), §6.10(b), ellipticity step: a rational maximal torus of the ambient
group admitting a rational admissible isomorphism from an elliptic maximal torus of the
endoscopic group is elliptic. -/
theorem admissibleElliptic : AdmissibleEllipticStatement := by
  intro F _ _ G L M hQS _ A b a f x hx hb φ hφ
  by_contra hne
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, φ y₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  -- the Galois action on the cocharacters of `T_a` has finite image
  have hU : IsTorus a.torus.toGrp := a.isMaximal.1
  have : Module.Finite ℤ (a.lattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus hU).finite_cocharacterLattice
  obtain ⟨L₀, hL₀⟩ := Endoscopy.LocalDuality.NormalizerCocycleLift.exists_finiteGalois_torusAction_eq
    F (AlgebraicClosure F) a.torus hU
  have : L₀.toIntermediateField.fixingSubgroup.FiniteIndex := by
    refine Subgroup.FiniteIndex.mk ?_
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have hfin : (Set.range (torusAction a)).Finite :=
    finite_range_of_trivial_on (torusAction a) L₀.toIntermediateField.fixingSubgroup
      fun g hg => LinearMap.ext (hL₀ g hg)
  -- an invariant integral functional on `X_*(T_a)` restricting to a multiple of `φ`
  obtain ⟨N, μ, hN, hμinv, hμi⟩ := exists_invariant_extension (scAction a) (torusAction a) hfin
    (a.corootMap (AlgebraicClosure F)) (a.corootMap_injective (AlgebraicClosure F))
    (fun σ y => a.corootMap_galois (AlgebraicClosure F) σ y) φ hφ
  -- the transported functional on `X_*(T_b)`
  let νb : b.lattice (AlgebraicClosure F) →+ ℤ :=
    { toFun := fun v => μ (v ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom)
      map_zero' := by simp
      map_add' := fun v v' => by simp [Preadditive.add_comp] }
  have hνbinv : ∀ σ v, νb (torusAction b σ v) = νb v := by
    intro σ v
    change μ (torusAction b σ v ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom) = μ (v ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom)
    rw [← cocharacter_galois_comp f.hom σ v]
    exact hμinv σ _
  let z : ℂ → TorusDualPoints a := expPoint μ
  let w : ℂ → TorusDualPoints b := expPoint νb
  have hw : ∀ s, dualPullback b a ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom) (z s) = w s := fun s => MonoidHom.ext fun _ => rfl
  have hzfix : ∀ s σ, (z s).comp (torusAction a σ).toAddMonoidHom.toMultiplicative = z s :=
    fun s σ => expPoint_comp_eq_self μ (torusAction a σ).toAddMonoidHom (hμinv σ) s
  have hwfix : ∀ s σ, (w s).comp (torusAction b σ).toAddMonoidHom.toMultiplicative = w s := by
    intro s σ
    rw [← hw s, ← dualPullback_galois b a f.hom σ (z s), hzfix]
  -- the points `w s` are trivial on the simply connected torus of `H`
  let ν₁ : b.scLattice (AlgebraicClosure F) →ₗ[ℤ] ℤ :=
    (νb.comp (b.corootMap (AlgebraicClosure F)).toAddMonoidHom).toIntLinearMap
  have hν₁ : ν₁ = 0 := by
    refine hb ν₁ fun σ y => ?_
    change νb (b.corootMap _ (scAction b σ y)) = νb (b.corootMap _ y)
    rw [← b.corootMap_galois (AlgebraicClosure F) σ y]
    exact hνbinv σ _
  have hsc : ∀ s, toScDual b (w s) = 1 := by
    intro s
    change (expPoint νb s).comp (b.corootMap (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative = 1
    refine expPoint_comp_eq_one νb (b.corootMap (AlgebraicClosure F)).toAddMonoidHom
      (fun y => ?_) s
    rw [LinearMap.toAddMonoidHom_coe]
    exact DFunLike.congr_fun hν₁ y
  set j := A.model.embed b
  have hcen : ∀ s, j (w s) ∈ Endoscopy.Data.center A.galoisL := fun s =>
    (dualModelCentre A.model A.quasiSplit.isConnectedReductive b (w s)).mpr (hsc s)
  -- continuity of `s ↦ j (w s)`
  obtain ⟨p, wv, hdiag⟩ := (A.model.isDual b).2.2.1
  have hval : Continuous fun s => (j (w s) : Matrix (Fin L.n) (Fin L.n) ℂ) := by
    have he : ∀ s, (j (w s) : Matrix (Fin L.n) (Fin L.n) ℂ) =
        (↑p⁻¹ : Matrix (Fin L.n) (Fin L.n) ℂ) *
          Matrix.diagonal (fun i => Complex.exp (s * νb (wv i))) *
          (p : Matrix (Fin L.n) (Fin L.n) ℂ) := by
      intro s
      have h1 : (j (w s) : Matrix (Fin L.n) (Fin L.n) ℂ) =
          (↑p⁻¹ : Matrix (Fin L.n) (Fin L.n) ℂ) *
            (↑(p * j (w s) * p⁻¹) : Matrix (Fin L.n) (Fin L.n) ℂ) *
            (p : Matrix (Fin L.n) (Fin L.n) ℂ) := by
        rw [← Units.val_mul, ← Units.val_mul]
        congr 1
        group
      rw [h1, hdiag]
      rfl
    simp only [he]
    refine (continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
      continuous_const
    exact continuous_pi fun i =>
      Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  have hinv : ∀ s, (j (w s))⁻¹ = j (w (-s)) := by
    intro s
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul]
    change j (expPoint νb s * expPoint νb (-s)) = 1
    rw [expPoint_mul_neg, map_one]
  have hcont : Continuous fun s => j (w s) := by
    refine Units.continuous_iff.mpr ⟨hval, ?_⟩
    simp only [hinv]
    exact hval.comp continuous_neg
  -- they lie in the fixed centre of `Ĥ`, hence by ellipticity in the centre of `Ĝ`
  have hZ : ∀ s, j (w s) ∈ Endoscopy.Data.center L := by
    intro s
    have hE := A.elliptic
    unfold ExtensionDatum.IsElliptic at hE
    refine hE ((isConnected_range hcont).isPreconnected.subset_connectedComponentIn ?_ ?_
      ⟨s, rfl⟩)
    · refine ⟨0, ?_⟩
      change j (expPoint νb 0) = 1
      rw [expPoint_zero, map_one]
    · rintro _ ⟨s', rfl⟩
      refine ⟨A.embed_mem_dual b (w s'), fun y hy => ?_⟩
      obtain ⟨g', hg'mem, hg'⟩ := A.exists_lift_embed b y.2
      have hq : y.1 * g'⁻¹ ∈ A.galoisL.dual := by
        rw [A.dual_eq]
        exact inl_mul_inv_mem hy hg'mem
      have hc1 := Subgroup.mem_centralizer_iff.mp (hcen s').2 _ hq
      have hc2 := hg' (w s')
      rw [hwfix] at hc2
      exact inl_commute _ y (commute_of_conj (Gp := ComplexGL L.n) hc1 hc2)
  -- hence the points `z s` are central, so trivial on the simply connected torus of `G`
  have hzc : ∀ s, toScDual a (z s) = 1 := by
    intro s
    refine (dualModelCentre M hQS.isConnectedReductive a (z s)).mp ?_
    have h := hx.2 (z s)
    simp only at h
    change x * A.model.embed b (dualPullback b a ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f.hom) (z s)) * x⁻¹ = M.embed a (z s) at h
    rw [hw] at h
    rw [← h, Subgroup.mem_centralizer_iff.mp (hZ s).2 x hx.1, mul_inv_cancel_right]
    exact hZ s
  have h1 : (expPoint μ 1).comp
      (a.corootMap (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative = 1 := hzc 1
  have h3 := congrArg Units.val (DFunLike.congr_fun h1 (ofAdd y₀))
  rw [expPoint_comp, MonoidHom.one_apply, Units.val_one, LinearMap.toAddMonoidHom_coe, hμi,
    one_mul] at h3
  have h2 : Complex.exp (((N * φ y₀ : ℤ) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_intCast]
    exact h3
  rw [← Complex.ofReal_exp, Complex.ofReal_eq_one, Real.exp_eq_one_iff] at h2
  exact mul_ne_zero hN hy₀ (by exact_mod_cast h2)

end Langlands.Stabilization.Elliptic.GaloisTransfer
