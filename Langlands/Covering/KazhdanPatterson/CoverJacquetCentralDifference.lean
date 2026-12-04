import Langlands.Covering.KazhdanPatterson.CoverPrincipalMatrixSection
import Langlands.Covering.KazhdanPatterson.CoveredEqualBlockWeyl
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Representation.Jacquet.PositiveOrbit

/-! # A nonzero central difference on the covered equal-block Jacquet module -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar blockSum)
open Shahidi ClosedSemidirect
open Multiplicative (ofAdd)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear ((r + 1) + (r + 1)) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "hr" => (Nat.succ_pos r)
local notation "B" => (twoBlocks (r + 1) (r + 1) hr hr)
local notation "T" => (kpParabolicTriple σ D hn B)
local notation "Mat" => Matrix (Fin (r + 1)) (Fin (r + 1)) F
local notation "Uplus" => (kpUpperBlockLift σ hn hr)
local notation "Uminus" => (kpLowerBlockLift σ hn hr)
local notation "w" => (kpSignedBlockWeyl σ hn hr)
local notation "weylConj" => (kpSignedBlockConjugation σ hn hr)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem matrix_mul_scalar_eq_smul (Y : Mat) (a : Fˣ) :
    Y * (scalar (n := r + 1) a).val = (a : F) • Y := by
  change Y * Matrix.diagonal (fun _ => (a : F)) = _
  ext i j
  simp [Matrix.mul_diagonal, mul_comm, smul_eq_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scalar_val_eq_smul_one (a : Fˣ) :
    (scalar (n := r + 1) a).val = (a : F) • (1 : Mat) := by
  simpa only [one_mul] using matrix_mul_scalar_eq_smul (1 : Mat) a

private theorem exists_kpUpperBlockLift_eq_of_mem_kpRadical :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ x : (T).U, ∃ X : Mat, Uplus (ofAdd X) = x.val := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro x
  have hx : x.val ∈ (kpRadicalSection σ hn B).range := x.property
  obtain ⟨y, hy⟩ := hx
  obtain ⟨X, hX⟩ := exists_upper_eq_of_mem_twoBlocks_unipotent hr y.val y.property
  exact ⟨X, (congrArg (kpRadicalSection σ hn B) (Subtype.ext hX)).trans hy⟩

set_option maxHeartbeats 4000000 in
/-- A nonnegative coefficient on the signed Weyl translates, positive at scalar
powers, detects a nonzero central difference on the actual normalized upper
Jacquet module. -/
theorem exists_kpJacquet_centralDifference_of_blockCoefficients
    {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear ((r + 1) + (r + 1)) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear ((r + 1) + (r + 1)) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F _
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∀ (A : SmoothRep.{0, u, v} ℂ (T).M), A.IsAdmissible →
      ∀ (z : (T).M), projection σ z.val = blockSum (scalar (ϖ ^ n), 1) →
      ∀ (c : ℂ), c ≠ 0 → (∀ v : A, A.representation z v = c • v) →
      ∀ (v : A) (ell : Module.Dual ℂ A) (j : GeneralLinear (r + 1) F → leviPreimage B σ),
        (∀ x, projection σ (j x).val = blockSum (x, 1)) →
        (∀ x, 0 ≤ (ell (A.representation (weylConj (j x) * (j x)⁻¹) v)).re) →
        (∀ k : ℕ,
          let x := scalar (n := r + 1) ((ϖ ^ (k * n))⁻¹)
          0 < (ell (A.representation (weylConj (j x) * (j x)⁻¹) v)).re) →
        let θ := trivialRadicalCharacter T
        let I := θ.normalizedInductionFunctor.obj A
        let J := θ.normalizedLocalizationFunctor.obj I
        ∃ f : I,
          (∀ x : σ.Extension, θ.eval (T).halfModulus A.representation f x = 0 ∨
            ∃ p : (T).P, θ.eval (T).halfModulus A.representation f x =
              θ.inducingRepresentation A.representation p v) ∧
          let q : J := Jacquet.Localization.mk I.representation (T).U θ.theta f
          J.representation z q ≠ c • q := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear ((r + 1) + (r + 1)) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F _
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : NonarchimedeanGroup (GeneralLinear ((r + 1) + (r + 1)) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F _
  have : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  classical
  intro A hA z hz c hc hzA v ell j hj hnonneg hpos θ I J
  let ρ := kpInducingRepresentation σ D hn B A
  obtain ⟨d, hd, f₀, hf₀, hsupp₀, hvalrange⟩ := exists_kpPrincipalMatrixSection hϖ σ D hn ρ
    (isAdmissible_kpInducingRepresentation σ D hn B A hA).1 v
  obtain ⟨f, hfeq⟩ : ∃ f : I, f = f₀ := ⟨f₀, rfl⟩
  let eval (f : I) (x : σ.Extension) := θ.eval (T).halfModulus A.representation f x
  let ev (x : σ.Extension) : I →ₗ[ℂ] A :=
    { toFun := fun f => eval f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsmul (s : ℂ) (h : I) (x : σ.Extension) : eval (s • h) x = s • eval h x :=
    map_smul (ev x) s h
  have hsub (h₁ h₂ : I) (x : σ.Extension) : eval (h₁ - h₂) x = eval h₁ x - eval h₂ x :=
    map_sub (ev x) h₁ h₂
  have hact (h : I) (y x : σ.Extension) : eval (I.representation y h) x = eval h (x * y) :=
    θ.normalizedInductionFunctor_obj_apply A y h x
  have hcov (h : I) (m : (T).M) (x : σ.Extension) :
      eval h ((m : σ.Extension) * x) = ((T).halfModulus m : ℂ) • A.representation m (eval h x) := by
    have h₀ := θ.normalizedInductionFunctor_covariant A h 1 m x
    rw [OneMemClass.coe_one, one_mul] at h₀
    have h₁ : (θ.theta 1 : ℂ) = 1 := rfl
    rw [h₁, one_mul] at h₀
    exact h₀
  have hf (Y : Mat) : eval f (Uminus (ofAdd Y)) = lowerBlockBallValue ϖ (d * n) v Y := by
    rw [hfeq]
    exact hf₀ Y
  have hsupp (x : σ.Extension) (hx : eval f x ≠ 0) :
      ∃ (p : (T).P) (Y : Mat), x = p.val * Uminus (ofAdd Y) := by
    rw [hfeq] at hx
    exact hsupp₀ x hx
  obtain ⟨f', hf'eq⟩ : ∃ f' : I,
      f' = ((T).inverseHalfModulus z : ℂ) • I.representation z.val f := ⟨_, rfl⟩
  have hf'x (x : σ.Extension) :
      eval f' x = ((T).inverseHalfModulus z : ℂ) • eval f (x * z.val) := by
    rw [hf'eq]
    exact (map_smul (ev x) _ _).trans (congrArg _ (hact f _ x))
  let a := (ϖ : F) ^ n
  obtain ⟨g, hgeq⟩ : ∃ g : I, g = c⁻¹ • (f' - c • f) := ⟨_, rfl⟩
  have hprojInv : projection σ z.val⁻¹ =
      blockSum ((scalar (ϖ ^ n) : GeneralLinear (r + 1) F)⁻¹, 1) := by
    rw [map_inv, hz, ← map_inv blockSum]
    rfl
  have hconj (Y : Mat) : z.val⁻¹ * Uminus (ofAdd Y) * z.val = Uminus (ofAdd (a • Y)) := by
    simpa only [inv_inv, Units.val_one, one_mul, matrix_mul_scalar_eq_smul,
      Units.val_pow_eq_pow_val, a]
      using conj_kpLowerBlockLift σ hn hr _ _ z.val⁻¹ hprojInv Y
  have htranslate (Y : Mat) : Uminus (ofAdd Y) * z.val = z.val * Uminus (ofAdd (a • Y)) := by
    rw [← hconj Y]
    group
  have hhalf : ((T).inverseHalfModulus z : ℂ) * ((T).halfModulus z : ℂ) = 1 := by
    rw [(T).inverseHalfModulus_eq_inv, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  have hf' (Y : Mat) :
      eval f' (Uminus (ofAdd Y)) = c • lowerBlockBallValue ϖ (d * n) v (a • Y) := by
    rw [hf'x, htranslate Y, hcov, smul_smul, hhalf, one_smul, hzA, hf]
  have hg (Y : Mat) : eval g (Uminus (ofAdd Y)) =
      lowerBlockBallValue ϖ (d * n) v (a • Y) - lowerBlockBallValue ϖ (d * n) v Y := by
    rw [hgeq, hsmul, hsub, hsmul, hf', hf, ← smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hg_support (x : σ.Extension) (hx : eval g x ≠ 0) :
      ∃ (p : (T).P) (Y : Mat), x = p.val * Uminus (ofAdd Y) := by
    by_cases h : eval f x ≠ 0
    · exact hsupp x h
    have h' : eval f (x * z.val) ≠ 0 := by
      intro he
      apply hx
      rw [hgeq, hsmul, hsub, hsmul, hf'x, he, not_ne_iff.mp h, smul_zero, smul_zero, sub_zero,
        smul_zero]
    obtain ⟨p, Y, he⟩ := hsupp _ h'
    have ha : a ≠ 0 := pow_ne_zero n ϖ.ne_zero
    have hY := hconj (a⁻¹ • Y)
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul] at hY
    refine ⟨p * (T).sectionM z⁻¹, a⁻¹ • Y, ?_⟩
    change x = p.val * z.val⁻¹ * Uminus (ofAdd (a⁻¹ • Y))
    apply mul_left_injective z.val
    change x * z.val = p.val * z.val⁻¹ * Uminus (ofAdd (a⁻¹ • Y)) * z.val
    rw [he, ← hY]
    group
  have hcase (Y : Mat) : eval g (Uminus (ofAdd Y)) = v ∨ eval g (Uminus (ofAdd Y)) = 0 := by
    rw [hg]
    by_cases hy : lowerBlockBall ϖ (d * n) Y
    · have hya := lowerBlockBall_smul_uniformizer_pow hϖ hy n
      exact Or.inr (by simp [lowerBlockBallValue, a, hy, hya])
    · by_cases hya : lowerBlockBall ϖ (d * n) (a • Y)
      · exact Or.inl (by simp [lowerBlockBallValue, hy, hya])
      · exact Or.inr (by simp [lowerBlockBallValue, hy, hya])
  have hhalf_nonneg (m : (T).M) (y : ℂ) (hy : 0 ≤ y.re) :
      0 ≤ (((T).halfModulus m : ℂ) * y).re := by
    rw [(T).halfModulus_apply, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) hy
  have hhalf_pos (m : (T).M) (y : ℂ) (hy : 0 < y.re) :
      0 < (((T).halfModulus m : ℂ) * y).re := by
    rw [(T).halfModulus_apply, Complex.re_ofReal_mul]
    exact mul_pos (NNReal.coe_pos.mpr (NNReal.sqrt_pos.mpr
      (pos_iff_ne_zero.mpr ((T).modulus m).ne_zero))) hy
  have hcell (x : GeneralLinear (r + 1) F) :
      eval g (w * Uplus (ofAdd x.val)) =
        ((T).halfModulus (weylConj (j x) * (j x)⁻¹) : ℂ) •
          A.representation (weylConj (j x) * (j x)⁻¹) (eval g (Uminus (ofAdd (x⁻¹).val))) := by
    let m : (T).M := weylConj (j x) * (j x)⁻¹
    let u : (T).U := ⟨Uplus (ofAdd (-(x⁻¹).val)), _, rfl⟩
    have he : w * Uplus (ofAdd x.val) = u.val * m.val * Uminus (ofAdd (x⁻¹).val) := by
      have h₀ := kpSignedBlockWeyl_mul_upper σ hn hr x (j x).val (hj x)
      dsimp only at h₀
      rw [h₀]
      change _ = Uplus (ofAdd (-(x⁻¹).val)) * (w * (j x).val * w⁻¹ * ((j x).val)⁻¹) *
        Uminus (ofAdd (x⁻¹).val)
      simp only [mul_assoc]
    rw [he]
    have h := θ.normalizedInductionFunctor_covariant A g u m (Uminus (ofAdd (x⁻¹).val))
    simpa only [show (θ.theta u : ℂ) = 1 from rfl, one_mul] using h
  have hnon (X : Mat) : 0 ≤ (ell (eval g (w * Uplus (ofAdd X)))).re := by
    by_cases hx : ∃ x : GeneralLinear (r + 1) F, x.val = X
    · obtain ⟨x, rfl⟩ := hx
      rw [hcell]
      rcases hcase (x⁻¹).val with h | h <;> rw [h]
      · rw [map_smul, smul_eq_mul]
        exact hhalf_nonneg _ _ (hnonneg x)
      · simp
    · have he : eval g (w * Uplus (ofAdd X)) = 0 := by
        by_contra h
        obtain ⟨p, Y, hp⟩ := hg_support _ h
        have he := congrArg (projection σ) hp
        rw [map_mul, map_mul, projection_kpSignedBlockWeyl, projection_kpUpperBlockLift,
          projection_kpLowerBlockLift] at he
        exact hx (exists_gl_of_signedBlockWeyl_mul_upper_eq_parabolic_mul_lower hr X Y
          ⟨projection σ p.val, p.property⟩ he)
      simp [he]
  let k := d - 1
  let x₀ := scalar (n := r + 1) ((ϖ ^ (k * n))⁻¹)
  have hx₀ : (x₀⁻¹).val = (ϖ : F) ^ (k * n) • (1 : Mat) := by
    change ((scalar ((ϖ ^ (k * n))⁻¹) : GeneralLinear (r + 1) F)⁻¹).val = _
    rw [← map_inv, inv_inv, scalar_val_eq_smul_one, Units.val_pow_eq_pow_val]
  have hdepth : k * n + n = d * n := by
    have he : k + 1 = d := by omega
    rw [← he, Nat.add_mul, one_mul]
  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun he => hn (by rw [he, Nat.cast_zero]))
  have hlt : k * n < d * n := by omega
  have hscale : a • (x₀⁻¹).val = (ϖ : F) ^ (d * n) • (1 : Mat) := by
    rw [hx₀, smul_smul]
    change ((ϖ : F) ^ n * (ϖ : F) ^ (k * n)) • (1 : Mat) = _
    rw [← pow_add, add_comm n, hdepth]
  have h0 : ¬ lowerBlockBall ϖ (d * n) (x₀⁻¹).val := by
    rw [hx₀, lowerBlockBall_uniformizer_pow_smul_one_iff hϖ]
    exact Nat.not_le_of_lt hlt
  have h1 : lowerBlockBall ϖ (d * n) (a • (x₀⁻¹).val) := by
    rw [hscale]
    exact (lowerBlockBall_uniformizer_pow_smul_one_iff hϖ _ _).mpr le_rfl
  have hgz : eval g (Uminus (ofAdd (x₀⁻¹).val)) = v := by
    rw [hg]
    unfold lowerBlockBallValue
    rw [ite_eq_left h1, ite_eq_right h0, sub_zero]
  let ell' : Module.Dual ℂ I :=
    ell.comp (ev (w * Uplus (ofAdd x₀.val)))
  have hval : 0 < (ell' g).re := by
    change 0 < (ell (eval g (w * Uplus (ofAdd x₀.val)))).re
    rw [hcell, hgz, map_smul, smul_eq_mul]
    exact hhalf_pos _ _ (hpos k)
  have htranslate_nonneg (u : (T).U) : 0 ≤ (ell' (I.representation u g)).re := by
    obtain ⟨X, hX⟩ := exists_kpUpperBlockLift_eq_of_mem_kpRadical σ D hn u
    change 0 ≤ (ell (eval g (w * Uplus (ofAdd x₀.val) * u.val))).re
    rw [← hX, mul_assoc, ← map_mul, ← ofAdd_add]
    exact hnon (x₀.val + X)
  have hU := isLimitOfCompactSubgroups_kpRadical σ D hn B
  have hJ₀ := Jacquet.mk_ne_zero_of_re_nonneg_on_orbit I.representation I.isSmooth
    (T).U hU g ell' hval htranslate_nonneg
  let mk : I →ₗ[ℂ] J := Jacquet.Localization.mk I.representation (T).U θ.theta
  have hmk : mk g ≠ 0 := by
    intro h
    have he := (Jacquet.Localization.mk_eq_zero I.representation (T).U θ.theta g).mp h
    change g ∈ Jacquet.Localization.relations I.representation (T).U 1 at he
    rw [Jacquet.Localization.relations_one] at he
    exact hJ₀
      ((Representation.Coinvariants.mk_eq_zero (I.representation.comp (T).U.subtype)).mpr he)
  refine ⟨f, ?_, ?_⟩
  · rw [hfeq]
    exact hvalrange
  change J.representation z (mk f) ≠ c • mk f
  have hdefect : J.representation z (mk f) - c • mk f = c • mk g := by
    have hJ : J.representation z (mk f) =
        ((T).inverseHalfModulus z : ℂ) • mk (I.representation z.val f) :=
      θ.normalizedLocalizationFunctor_obj_apply I z f
    rw [hJ, hgeq, hf'eq, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, map_sub, map_smul,
      map_smul]
  intro he
  rw [he, sub_self] at hdefect
  exact hmk ((smul_eq_zero.mp hdefect.symm).resolve_left hc)

end Langlands.KazhdanPatterson
