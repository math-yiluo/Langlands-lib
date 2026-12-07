import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacketBijection
import Langlands.Representation.Compact.MatrixUnitarization

/-!
# Eligible compact-complement types from finite-dimensional representations

Let `πV` be a representation of the signature unitary group `U = U(n - 1, 1) × U(n)^{I ∖ {d}}`
on a nonzero finite-dimensional complex space `V`, with continuous matrix coefficients, with
differential `ξ` along tangent curves, with central character `η`, and such that at every place
`i ≠ d` the centre of the enveloping algebra of `𝔤𝔩_n(ℂ)` acts through `ξ` by scalars. A nonzero
subspace of `V` of minimal dimension among the subspaces stable under the compact complement `J`
gives, after Haar unitarization, an eligible compact-complement type in the sense of
`IsHarrisMatrixEligibleType`.
-/

noncomputable section

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u a

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "J" => harrisMatrixCompactComplement n d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "e" => harrisMatrixUnitaryProductEquiv n d
local notation "inc" => harrisFactorInclusion n d
local notation "pr" => harrisFactorProjection n d
local notation "σm" => harrisArchimedeanInvolution n I d

/-! ## The complement Lie projection -/

/-- The projection of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` onto the components away from `d`. -/
def harrisMatrixComplementLieProjection : L →ₗ⁅ℂ⁆ L where
  toFun X := HarrisUnitaryLieAlgebra.mk fun i => if i = d then 0 else X.matrices i
  map_add' X Y := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    by_cases h : i = d <;> simp [h]
  map_smul' c X := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    by_cases h : i = d <;> simp [h]
  map_lie' {X Y} := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    by_cases h : i = d <;> simp [h]

local notation "Pc" => harrisMatrixComplementLieProjection n d

theorem harrisMatrixComplementLieProjection_matrices (X : L) (i : I) :
    (Pc X).matrices i = if i = d then 0 else X.matrices i :=
  rfl

theorem harrisMatrixComplementLieProjection_factor (X : HarrisUnitaryLieAlgebra n Unit) :
    Pc (harrisFactorLieInclusion n d X) = 0 := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  rw [harrisMatrixComplementLieProjection_matrices]
  split_ifs with h
  · rfl
  · change (Pi.single d (X.matrices ()) : M) i = 0
    exact Pi.single_eq_of_ne h _

theorem harrisMatrixComplementLieProjection_place {i : I} (hi : i ≠ d)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    Pc (harrisMatrixPlaceLie n I i Z) = harrisMatrixPlaceLie n I i Z := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  rw [harrisMatrixComplementLieProjection_matrices]
  split_ifs with h
  · subst h
    change (0 : Matrix (Fin n) (Fin n) ℂ) =
      (Pi.single i (Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n)) Z) : M) j
    rw [Pi.single_eq_of_ne (Ne.symm hi)]
  · rfl

theorem harrisMatrixComplementLieProjection_realForm {Y : L}
    (hY : Y ∈ harrisUnitaryRealForm n I d) : Pc Y ∈ harrisUnitaryRealForm n I d := by
  change (Pc Y).matrices + σm (Pc Y).matrices = 0
  change Y.matrices + σm Y.matrices = 0 at hY
  funext i
  have h := congrFun hY i
  change Y.matrices i + signatureAdjoint n (if i = d then n - 1 else n) (Y.matrices i) = 0 at h
  change (Pc Y).matrices i +
    signatureAdjoint n (if i = d then n - 1 else n) ((Pc Y).matrices i) = 0
  rw [harrisMatrixComplementLieProjection_matrices]
  split_ifs with hi
  · simp [signatureAdjoint]
  · simp only [hi, ↓reduceIte] at h
    exact h

/-- Every element of the complexified Lie algebra is `Y + (-i) Z` with `Y` and `Z` in the real
form. -/
theorem exists_harrisMatrixRealForm_decomposition (X : L) :
    ∃ Y Z : L, Y ∈ harrisUnitaryRealForm n I d ∧ Z ∈ harrisUnitaryRealForm n I d ∧
      X = Y + (-Complex.I) • Z := by
  have hsub (P Q : M) : σm (P - Q) = σm P - σm Q := (σm).linear.map_sub P Q
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [star_div₀, star_one, star_ofNat]
  set A := X.matrices with hA
  refine ⟨HarrisUnitaryLieAlgebra.mk ((1 / 2 : ℂ) • (A - σm A)),
    HarrisUnitaryLieAlgebra.mk ((1 / 2 : ℂ) • (Complex.I • A - σm (Complex.I • A))), ?_, ?_, ?_⟩
  · change (1 / 2 : ℂ) • (A - σm A) + σm ((1 / 2 : ℂ) • (A - σm A)) = 0
    rw [harrisUnitaryAdjoint_smul, hsub, AlgebraInvolution.apply_apply, hhalf]
    module
  · change (1 / 2 : ℂ) • (Complex.I • A - σm (Complex.I • A)) +
      σm ((1 / 2 : ℂ) • (Complex.I • A - σm (Complex.I • A))) = 0
    simp only [harrisUnitaryAdjoint_smul, hsub, AlgebraInvolution.apply_apply,
      Complex.star_def, Complex.conj_I, smul_sub, smul_smul, map_neg, map_mul, map_div₀, map_one,
      map_ofNat]
    module
  · apply HarrisUnitaryLieAlgebra.ext
    change A = (1 / 2 : ℂ) • (A - σm A) +
      (-Complex.I) • ((1 / 2 : ℂ) • (Complex.I • A - σm (Complex.I • A)))
    simp only [harrisUnitaryAdjoint_smul, Complex.star_def, Complex.conj_I, smul_sub, smul_smul]
    have hI : (-Complex.I) * ((1 / 2 : ℂ) * Complex.I) = 1 / 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    have hI' : (-Complex.I) * ((1 / 2 : ℂ) * -Complex.I) = -(1 / 2) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hI, hI']
    module

/-! ## Coordinates of the compact-complement component -/

theorem harrisMatrixUnitaryProductEquiv_symm_snd_coord (g : U) (i : I) :
    ((((e).symm g).2 : U) : Mˣ).val i = if i = d then 1 else (g : Mˣ).val i := by
  change (((inc (pr g))⁻¹ * g : U) : Mˣ).val i = _
  rw [← map_inv]
  change (Pi.mulSingle d (((pr g⁻¹ : ↥(HarrisUnitaryGroup n Unit ())) :
      (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ).val ()) : M) i *
    (g : Mˣ).val i = _
  split_ifs with h
  · subst i
    rw [Pi.mulSingle_eq_same]
    change ((g⁻¹ : U) : Mˣ).val d * (g : Mˣ).val d = 1
    rw [← Pi.mul_apply, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  · rw [Pi.mulSingle_eq_of_ne h, one_mul]

theorem harrisMatrixUnitaryProductEquiv_symm_snd_inv_coord (g : U) (i : I) :
    (((((e).symm g).2)⁻¹ : U) : Mˣ).val i = if i = d then 1 else ((g⁻¹ : U) : Mˣ).val i := by
  have h : (((e).symm g).2)⁻¹ = ((e).symm g⁻¹).2 := by
    rw [map_inv, Prod.snd_inv]
  rw [show ((((e).symm g).2)⁻¹ : U) = (((e).symm g⁻¹).2 : U) from congrArg Subtype.val h]
  exact harrisMatrixUnitaryProductEquiv_symm_snd_coord n d g⁻¹ i

/-- The compact-complement component of a tangent curve is tangent to the complement part. -/
theorem IsHarrisUnitaryTangent.harrisMatrixComplement {γ : ℝ → U} {X : L}
    (hγ : IsHarrisUnitaryTangent γ X) :
    IsHarrisUnitaryTangent (fun t => (((e).symm (γ t)).2 : U)) (Pc X) := by
  refine ⟨?_, fun i a b => ?_⟩
  · change (((e).symm (γ 0)).2 : U) = 1
    rw [hγ.1, map_one]
    rfl
  · have hc (t : ℝ) : (((((e).symm (γ t)).2 : U) : Mˣ) : M) i a b =
        if i = d then (1 : Matrix (Fin n) (Fin n) ℂ) a b else ((γ t : Mˣ) : M) i a b := by
      rw [harrisMatrixUnitaryProductEquiv_symm_snd_coord]
      split_ifs <;> rfl
    simp only [hc]
    rw [harrisMatrixComplementLieProjection_matrices]
    split_ifs with h
    · exact hasDerivAt_const _ _
    · exact hγ.2 i a b

open scoped Matrix.Norms.Operator in
/-- Conjugating a tangent curve applies the adjoint action to its tangent vector. -/
theorem IsHarrisUnitaryTangent.harrisMatrixConj [Fintype I] {γ : ℝ → U} {X : L}
    (hγ : IsHarrisUnitaryTangent γ X) (g : U) :
    IsHarrisUnitaryTangent (fun t => g * γ t * g⁻¹) (HarrisUnitaryGroup.adjoint n I d g X) := by
  refine ⟨by
    change g * γ 0 * g⁻¹ = 1
    rw [hγ.1, mul_one, mul_inv_cancel], fun i a b => ?_⟩
  let u : M := ((g : Mˣ) : M)
  let v : M := (((g : Mˣ)⁻¹ : Mˣ) : M)
  have hd : HasDerivAt (fun t => u * harrisUnitaryMatrix (γ t) * v) (u * X.matrices * v) 0 :=
    (hγ.hasDerivAt_matrix.const_mul u).mul_const v
  let Lf : M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℂ a b ∘ₗ LinearMap.proj i)
  exact Lf.hasFDerivAt.comp_hasDerivAt 0 hd

theorem harrisMatrixComplement_adjoint (k : U) (X : L) :
    HarrisUnitaryGroup.adjoint n I d (((e).symm k).2 : U) (Pc X) =
      Pc (HarrisUnitaryGroup.adjoint n I d k X) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  change ((((e).symm k).2 : U) : Mˣ).val i * (Pc X).matrices i *
      (((((e).symm k).2)⁻¹ : U) : Mˣ).val i = (Pc (HarrisUnitaryGroup.adjoint n I d k X)).matrices i
  rw [harrisMatrixComplementLieProjection_matrices, harrisMatrixComplementLieProjection_matrices,
    harrisMatrixUnitaryProductEquiv_symm_snd_coord, harrisMatrixUnitaryProductEquiv_symm_snd_inv_coord]
  split_ifs with h
  · rw [mul_zero, zero_mul]
  · rfl

/-! ## Restriction of enveloping actions -/

theorem lift_restrictLieAction_apply {𝔩 V : Type*} [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
    [AddCommGroup V] [Module ℂ V] (ρ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V) (S : Submodule ℂ V)
    (hS : ∀ X, ∀ v ∈ S, ρ X v ∈ S) (z : UniversalEnvelopingAlgebra ℂ 𝔩) (w : S) :
    ((UniversalEnvelopingAlgebra.lift ℂ (restrictLieAction ρ S hS) z w : S) : V) =
      UniversalEnvelopingAlgebra.lift ℂ ρ z w := by
  induction z using InfinitesimalCharacter.envInduction generalizing w with
  | algebraMap r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, Submodule.coe_smul]
  | ι x =>
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
      restrictLieAction_apply]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hx, hy]

theorem lift_restrictLieAction_eq_smul {𝔩 V : Type*} [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
    [AddCommGroup V] [Module ℂ V] (ρ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V) (S : Submodule ℂ V)
    (hS : ∀ X, ∀ v ∈ S, ρ X v ∈ S) {z : UniversalEnvelopingAlgebra ℂ 𝔩} {c : ℂ}
    (h : UniversalEnvelopingAlgebra.lift ℂ ρ z = c • 1) :
    UniversalEnvelopingAlgebra.lift ℂ (restrictLieAction ρ S hS) z = c • 1 := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  rw [lift_restrictLieAction_apply, h]
  rfl

/-! ## Conjugation of matrices -/

/-- Conjugation by an invertible matrix as an algebra homomorphism. -/
def harrisMatrixConjAlgHom {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) (hB : IsUnit B) :
    Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun A := B * A * B⁻¹
  map_one' := by
    rw [mul_one, Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)]
  map_mul' A A' := by
    have h := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
    calc B * (A * A') * B⁻¹ = B * A * (B⁻¹ * B) * A' * B⁻¹ := by
          rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = B * A * B⁻¹ * (B * A' * B⁻¹) := by simp only [Matrix.mul_assoc]
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' A A' := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)]

theorem harrisMatrixConjAlgHom_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) (hB : IsUnit B)
    (A : Matrix (Fin m) (Fin m) ℂ) : harrisMatrixConjAlgHom B hB A = B * A * B⁻¹ :=
  rfl

/-! ## The construction -/

variable {V : Type a} [AddCommGroup V] [Module ℂ V]
  (πV : ↥(HarrisUnitaryGroup n I d) →* Module.End ℂ V)
  (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
  (η : Subgroup.center ↥(HarrisUnitaryGroup n I d) →* ℂˣ)

/-- The covariance of a differential: `πV g ξ(Y) = ξ(Ad g Y) πV g`. -/
theorem harrisMatrix_covariance [Finite I] [FiniteDimensional ℂ V]
    (hdiff : ∀ (γ : ℝ → U) (X : L), IsHarrisUnitaryTangent γ X →
      ∀ (v : V) (ℓ : Module.Dual ℂ V), HasDerivAt (fun t => ℓ (πV (γ t) v)) (ℓ (ξ X v)) 0)
    (g : U) (Y : L) : πV g * ξ Y = ξ (HarrisUnitaryGroup.adjoint n I d g Y) * πV g := by
  let _ : Fintype I := Fintype.ofFinite I
  have hreal (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) :
      πV g * ξ Y = ξ (HarrisUnitaryGroup.adjoint n I d g Y) * πV g := by
    let γ := harrisUnitaryExpCurve Y hY
    have hγ : IsHarrisUnitaryTangent γ Y := isHarrisUnitaryTangent_expCurve Y hY
    apply LinearMap.ext
    intro w
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    rw [map_sub, sub_eq_zero]
    have h₁ := hdiff _ _ (IsHarrisUnitaryTangent.harrisMatrixConj n d hγ g) (πV g w) ℓ
    have h₂ := hdiff _ _ hγ w (ℓ.comp (πV g))
    have heq : (fun t => ℓ (πV (g * γ t * g⁻¹) (πV g w))) = fun t => (ℓ.comp (πV g)) (πV (γ t) w) := by
      funext t
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← Module.End.mul_apply
        (πV g⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rfl
    rw [heq] at h₁
    exact h₂.unique h₁
  obtain ⟨Y₁, Y₂, h₁, h₂, rfl⟩ := exists_harrisMatrixRealForm_decomposition n d Y
  simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hreal Y₁ h₁,
    hreal Y₂ h₂]

/-- Existence of a nonzero `J`-stable subspace of minimal dimension. -/
theorem exists_harrisMatrixMinimalComplementSubspace [FiniteDimensional ℂ V] [Nontrivial V] :
    ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ (∀ c : J, ∀ v ∈ W, πV c v ∈ W) ∧
      ∀ S : Submodule ℂ V, S ≤ W → S ≠ ⊥ → (∀ c : J, ∀ v ∈ S, πV c v ∈ S) → S = W := by
  classical
  have hex : ∃ k, ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ (∀ c : J, ∀ v ∈ W, πV c v ∈ W) ∧
      Module.finrank ℂ W = k :=
    ⟨_, ⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top, rfl⟩
  obtain ⟨W, hW0, hWi, hWk⟩ := Nat.find_spec hex
  refine ⟨W, hW0, hWi, fun S hSW hS0 hSi => ?_⟩
  refine Submodule.eq_of_le_of_finrank_le hSW ?_
  rw [hWk]
  exact Nat.find_min' hex ⟨S, hS0, hSi, rfl⟩

/-- The restriction of a linear representation to a stable subspace. -/
def harrisMatrixRestrictHom {H : Type*} [Monoid H] (ρ : H →* Module.End ℂ V)
    (S : Submodule ℂ V) (hS : ∀ h, ∀ v ∈ S, ρ h v ∈ S) : H →* Module.End ℂ S where
  toFun h := (ρ h).restrict (hS h)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [LinearMap.restrict_apply]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [LinearMap.restrict_apply]

theorem harrisMatrixRestrictHom_apply {H : Type*} [Monoid H] (ρ : H →* Module.End ℂ V)
    (S : Submodule ℂ V) (hS : ∀ h, ∀ v ∈ S, ρ h v ∈ S) (h : H) (v : S) :
    ((harrisMatrixRestrictHom ρ S hS h v : S) : V) = ρ h v :=
  rfl

/-- A subspace stable under the compact complement is stable under the differential along the
complement components. -/
theorem harrisMatrix_complementLie_stable [Finite I]
    (hdiff : ∀ (γ : ℝ → U) (X : L), IsHarrisUnitaryTangent γ X →
      ∀ (v : V) (ℓ : Module.Dual ℂ V), HasDerivAt (fun t => ℓ (πV (γ t) v)) (ℓ (ξ X v)) 0)
    (W : Submodule ℂ V) (hW : ∀ c : J, ∀ v ∈ W, πV c v ∈ W) (X : L) (v : V) (hv : v ∈ W) :
    ξ (Pc X) v ∈ W := by
  let _ : Fintype I := Fintype.ofFinite I
  have hreal (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) : ξ (Pc Y) v ∈ W := by
    have hγ := IsHarrisUnitaryTangent.harrisMatrixComplement n d
      (isHarrisUnitaryTangent_expCurve Y hY)
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ℓ hℓ
    have h₁ : HasDerivAt (fun _ : ℝ => (0 : ℂ)) (ℓ (ξ (Pc Y) v)) 0 := by
      convert hdiff _ _ hγ v ℓ using 1
      funext t
      exact ((Submodule.mem_dualAnnihilator ℓ).mp hℓ _ (hW _ v hv)).symm
    exact h₁.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  obtain ⟨Y₁, Y₂, h₁, h₂, rfl⟩ := exists_harrisMatrixRealForm_decomposition n d X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact W.add_mem (hreal Y₁ h₁) (W.smul_mem _ (hreal Y₂ h₂))

/-- **Eligible types from finite-dimensional representations.** A representation of `U` on a
nonzero finite-dimensional space with continuous matrix coefficients, differential `ξ` along
tangent curves, central character `η`, and scalar action of the centre of the enveloping algebra
at every place `i ≠ d`, yields an eligible compact-complement type. -/
def HarrisMatrixEligibleTypeExistenceStatement [Finite I] [FiniteDimensional ℂ V] : Prop :=
  Nontrivial V →
  (∀ (v : V) (ℓ : Module.Dual ℂ V),
    Continuous fun g : ↥(HarrisUnitaryGroup n I d) => ℓ (πV g v)) →
  (∀ (γ : ℝ → ↥(HarrisUnitaryGroup n I d)) (X : HarrisUnitaryLieAlgebra n I),
    IsHarrisUnitaryTangent γ X →
    ∀ (v : V) (ℓ : Module.Dual ℂ V), HasDerivAt (fun t => ℓ (πV (γ t) v)) (ℓ (ξ X v)) 0) →
  (∀ z : Subgroup.center ↥(HarrisUnitaryGroup n I d), πV z = ((η z : ℂˣ) : ℂ) • 1) →
  (∀ i, i ≠ d → ∀ z : Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)),
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n I i)) z = c • 1) →
  ∃ (m : ℕ) (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
    (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ),
    IsHarrisMatrixEligibleType n d η ξ τ dτ

theorem harrisMatrixEligibleTypeExistence_statement [Finite I] [FiniteDimensional ℂ V] :
    HarrisMatrixEligibleTypeExistenceStatement n d πV ξ η := by
  classical
  intro hV hcont hdiff hcent hplace
  let _ : Fintype I := Fintype.ofFinite I
  have : CompactSpace J := compactSpace_harrisMatrixCompactComplement n d
  obtain ⟨W, hW0, hWi, hmin⟩ := exists_harrisMatrixMinimalComplementSubspace n d πV
  have hst : ∀ X, ∀ v ∈ W, (ξ.comp Pc) X v ∈ W := fun X v hv =>
    harrisMatrix_complementLie_stable n d πV ξ hdiff W hWi X v hv
  set m := Module.finrank ℂ W with hm
  let b : Module.Basis (Fin m) ℂ W := Module.finBasis ℂ W
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  let ρW : J →* Module.End ℂ W :=
    harrisMatrixRestrictHom (πV.comp (J).subtype) W (fun c v hv => hWi c v hv)
  let toM : Module.End ℂ W ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrixAlgEquiv b
  let τ₀ : J →* Matrix (Fin m) (Fin m) ℂ := toM.toMonoidHom.comp ρW
  have hτ₀ (c : J) (p q : Fin m) : τ₀ c p q = (b.coord p ∘ₗ r) (πV c (b q)) := by
    change LinearMap.toMatrixAlgEquiv b (ρW c) p q = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    have h : r (πV c (b q)) = ρW c (b q) := LinearMap.congr_fun hr (ρW c (b q))
    rw [LinearMap.comp_apply, h, Module.Basis.coord_apply]
  have hτ₀c : Continuous τ₀ := by
    refine continuous_matrix fun p q => ?_
    simp only [hτ₀]
    exact (hcont (b q : V) (b.coord p ∘ₗ r)).comp continuous_subtype_val
  obtain ⟨B, hB, hBu⟩ := Langlands.CompactUnitary.exists_isUnit_conj_mem_unitaryGroup τ₀ hτ₀c
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  let cj := harrisMatrixConjAlgHom B hB
  let τ : J →* Matrix (Fin m) (Fin m) ℂ := cj.toRingHom.toMonoidHom.comp τ₀
  let R := restrictLieAction (ξ.comp Pc) W hst
  let dτ₀ : L →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ := toM.toAlgHom.toLieHom.comp R
  let dτ : L →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ := cj.toLieHom.comp dτ₀
  have hdτ₀ (X : L) (p q : Fin m) : dτ₀ X p q = (b.coord p ∘ₗ r) (ξ (Pc X) (b q)) := by
    change LinearMap.toMatrixAlgEquiv b (R X) p q = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    have h : r (ξ (Pc X) (b q)) = R X (b q) := LinearMap.congr_fun hr (R X (b q))
    rw [LinearMap.comp_apply, h, Module.Basis.coord_apply]
  refine ⟨m, τ, dτ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun h => hW0 (Submodule.finrank_eq_zero.mp h)
  · change Continuous fun c => B * τ₀ c * B⁻¹
    exact (continuous_const.matrix_mul hτ₀c).matrix_mul continuous_const
  · exact hBu
  · intro W' hW'
    by_cases h0 : W' = ⊥
    · exact Or.inl h0
    right
    let T : (Fin m → ℂ) →ₗ[ℂ] V :=
      W.subtype ∘ₗ b.equivFun.symm.toLinearMap ∘ₗ Matrix.mulVecLin B⁻¹
    have hT (c : J) (x : Fin m → ℂ) : T (τ c *ᵥ x) = πV c (T x) := by
      have hBx : B⁻¹ *ᵥ (τ c *ᵥ x) = τ₀ c *ᵥ (B⁻¹ *ᵥ x) := by
        change B⁻¹ *ᵥ ((B * τ₀ c * B⁻¹) *ᵥ x) = _
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdet,
          Matrix.one_mul]
      obtain ⟨y, hy⟩ := b.equivFun.surjective (B⁻¹ *ᵥ x)
      have h1 : τ₀ c *ᵥ b.equivFun y = b.equivFun (ρW c y) := by
        simp only [Module.Basis.equivFun_apply]
        exact LinearMap.toMatrix_mulVec_repr b b (ρW c) y
      change W.subtype (b.equivFun.symm (B⁻¹ *ᵥ (τ c *ᵥ x))) =
        πV c (W.subtype (b.equivFun.symm (B⁻¹ *ᵥ x)))
      rw [hBx, ← hy, h1, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      rfl
    have hTinj : Function.Injective T := by
      intro x y hxy
      have h' : B⁻¹ *ᵥ x = B⁻¹ *ᵥ y := b.equivFun.symm.injective (W.injective_subtype hxy)
      have h'' := congrArg (fun z => B *ᵥ z) h'
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]
        using h''
    have hmap : W'.map T = W := by
      refine hmin _ ?_ ?_ ?_
      · rintro _ ⟨w, -, rfl⟩
        exact (b.equivFun.symm (B⁻¹ *ᵥ w)).2
      · intro h
        exact h0 (Submodule.map_injective_of_injective hTinj (h.trans (Submodule.map_bot T).symm))
      · rintro c _ ⟨w, hw, rfl⟩
        exact ⟨τ c *ᵥ w, hW' c w hw, hT c w⟩
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : T x ∈ W'.map T := hmap ▸ (b.equivFun.symm (B⁻¹ *ᵥ x)).2
    obtain ⟨w, hw, hwx⟩ := hx
    exact hTinj hwx ▸ hw
  · intro γ X hγ i l
    have hc := IsHarrisUnitaryTangent.harrisMatrixComplement n d hγ
    have hent (p q : Fin m) :
        HasDerivAt (fun t => τ₀ ((e).symm (γ t)).2 p q) (dτ₀ X p q) 0 := by
      simp only [hτ₀, hdτ₀]
      exact hdiff _ _ hc (b q : V) (b.coord p ∘ₗ r)
    change HasDerivAt (fun t => (B * τ₀ ((e).symm (γ t)).2 * B⁻¹) i l)
      ((B * dτ₀ X * B⁻¹) i l) 0
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun q _ => HasDerivAt.mul_const
      (HasDerivAt.fun_sum fun p _ => HasDerivAt.const_mul _ (hent p q)) _
  · intro k X
    have hV : πV (((e).symm k.val).2 : U) * ξ (Pc X) =
        ξ (Pc (HarrisUnitaryGroup.adjoint n I d k.val X)) * πV (((e).symm k.val).2 : U) := by
      rw [harrisMatrix_covariance n d πV ξ hdiff, harrisMatrixComplement_adjoint]
    have hW : ρW ((e).symm k.val).2 * R X =
        R (HarrisUnitaryGroup.adjoint n I d k.val X) * ρW ((e).symm k.val).2 := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact LinearMap.congr_fun hV (w : V)
    change cj (toM (ρW ((e).symm k.val).2)) * cj (toM (R X)) =
      cj (toM (R (HarrisUnitaryGroup.adjoint n I d k.val X))) * cj (toM (ρW ((e).symm k.val).2))
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hW]
  · intro c hc
    have hW : ρW c = ((η ⟨c, hc⟩ : ℂˣ) : ℂ) • 1 := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact LinearMap.congr_fun (hcent ⟨c, hc⟩) (w : V)
    change cj (toM (ρW c)) = _
    rw [hW, map_smul, map_one, map_smul, map_one]
  · intro X
    have h0 : R (harrisFactorLieInclusion n d X) = 0 := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      change ξ (Pc (harrisFactorLieInclusion n d X)) w = 0
      rw [harrisMatrixComplementLieProjection_factor, map_zero, LinearMap.zero_apply]
    change cj (toM (R (harrisFactorLieInclusion n d X))) = 0
    rw [h0, map_zero, map_zero]
  · intro i hi z
    obtain ⟨c, hc⟩ := hplace i hi z
    refine ⟨c, hc, ?_⟩
    have hst' : ∀ Z, ∀ v ∈ W, (ξ.comp (harrisMatrixPlaceLie n I i)) Z v ∈ W := by
      intro Z v hv
      have h := hst (harrisMatrixPlaceLie n I i Z) v hv
      rwa [LieHom.comp_apply, harrisMatrixComplementLieProjection_place n d hi] at h
    let R' := restrictLieAction (ξ.comp (harrisMatrixPlaceLie n I i)) W hst'
    have hRR (Z : Matrix (Fin n) (Fin n) ℂ) : R (harrisMatrixPlaceLie n I i Z) = R' Z := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      change ξ (Pc (harrisMatrixPlaceLie n I i Z)) w = ξ (harrisMatrixPlaceLie n I i Z) w
      rw [harrisMatrixComplementLieProjection_place n d hi]
    have hcomp : (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).toAlgHom.toLieHom.comp
        (dτ.comp (harrisMatrixPlaceLie n I i)) =
        ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).toAlgHom.comp
          (cj.comp toM.toAlgHom)).toLieHom.comp R' := by
      apply LieHom.ext
      intro Z
      change Matrix.toLinAlgEquiv' (cj (toM (R (harrisMatrixPlaceLie n I i Z)))) =
        Matrix.toLinAlgEquiv' (cj (toM (R' Z)))
      rw [hRR]
    rw [hcomp, universalEnvelopingLift_algHom_comp, AlgHom.comp_apply,
      lift_restrictLieAction_eq_smul _ W hst' hc, map_smul, map_one]

end Langlands.Shimura.KottwitzReal
