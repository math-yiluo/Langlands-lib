import Langlands.Global.Factors.CuspidalPairEisensteinJointRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransportIntegrability
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedHeightGrowth
import Langlands.Automorphic.RealPlaceParameterNormPowerTwist
import Langlands.Global.RankinSelberg.ComplexPlaceWhittakerAnalyticProof
import Langlands.Global.RankinSelberg.CuspCentralBound

/-!
# Moderate growth of the joint realization of a pair of cusp forms

The slot maps of the cusp-form joint realization `cuspidalJointRealization` have moderate growth
with one exponent for all places, all fixed data and all block models
(`exists_isModerate_cuspidalJoint`, stated with the predicate `IsModerateJoint`). The exponent comes from the power bound
`|φ(g)| ≤ C |det g|^β` of cusp forms (`CuspCentralBound.exists_norm_evaluate_le_rpow`), with `β`
depending only on the cuspidal realization: at one infinite place the determinant absolute value
of `g` and its inverse are bounded by a power of the height of `g` (`absDet_rpow_inclusion_le`).

The general part of the module shows that moderate growth is stable under sums and scalar
multiples, that products of block maps with power bounds have moderate growth
(`isModerateRealization_productRealization`), and that a property of slot maps stable under sums
and scalar multiples holds for all slot maps once it holds on pure tensors
(`slotRealization_of_tprod`).
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear

section Moderate

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

/-- Moderate growth with a fixed exponent is stable under sums. -/
theorem IsModerateRealization.add {ρ₁ ρ₂ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)} {c₀ : ℝ}
    (h₁ : IsModerateRealization ρ₁ c₀) (h₂ : IsModerateRealization ρ₂ c₀) :
    IsModerateRealization (ρ₁ + ρ₂) c₀ := by
  intro v
  obtain ⟨C₁, hC₁⟩ := h₁ v
  obtain ⟨C₂, hC₂⟩ := h₂ v
  refine ⟨C₁ + C₂, fun m => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC₁ m) (hC₂ m))

/-- Moderate growth with a fixed exponent is stable under scalar multiples. -/
theorem IsModerateRealization.smul {ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)} {c₀ : ℝ}
    (h : IsModerateRealization ρ c₀) (r : ℂ) : IsModerateRealization (r • ρ) c₀ := by
  intro v
  obtain ⟨C, hC⟩ := h v
  refine ⟨‖r‖ * C, fun m => ?_⟩
  rw [LinearMap.smul_apply, Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC m) (norm_nonneg r)

/-- Products of block maps with values bounded by a fixed power `c` of the height have moderate
growth with exponent `c` times the number of blocks. -/
theorem isModerateRealization_productRealization
    (f : ∀ b, (π b).KFinite →ₗ[ℂ] (Langlands.GeneralLinear (B.size b) F → ℂ)) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ b u, ∃ C : ℝ, ∀ g, ‖f b u g‖ ≤ C * unitHeight g ^ c) :
    IsModerateRealization (productRealization f) (c * B.length) := by
  intro v
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    choose C hC using fun b => hf b (u b)
    refine ⟨‖r‖ * ∏ b, max (C b) 0, fun m => ?_⟩
    rw [map_smul, productRealization_tprod, Pi.smul_apply, norm_smul, norm_prod, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg r)
    set H := unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m)
    have hH : 0 ≤ H := BlockUniformGrowth.unitHeight_nonneg _
    calc ∏ b, ‖f b (u b) (m b)‖ ≤ ∏ _b : Fin B.length, (max (C _b) 0 * H ^ c) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ =>
            (hC b (m b)).trans (mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow (BlockUniformGrowth.unitHeight_nonneg _)
                (unitHeight_leviComponent_le m b) hc)
              (Real.rpow_nonneg (BlockUniformGrowth.unitHeight_nonneg _) _) (le_max_right _ _))
      _ = (∏ b, max (C b) 0) * H ^ (c * B.length) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Real.rpow_mul hH, Real.rpow_natCast]
  | add v w hv hw =>
    obtain ⟨C₁, h₁⟩ := hv
    obtain ⟨C₂, h₂⟩ := hw
    refine ⟨C₁ + C₂, fun m => ?_⟩
    rw [map_add, Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ m) (h₂ m))

end Moderate

section JointReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

/-- A property of one-place maps that is stable under sums and scalar multiples holds for all
slot maps of `Θ` once it holds when every fixed coefficient vector is a pure tensor. -/
theorem slotRealization_of_tprod {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    {P : ∀ i, (LeviCoefficients (π i) →ₗ[ℂ] (B.Levi (𝕜 i) → ℂ)) → Prop}
    (hadd : ∀ i ρ₁ ρ₂, P i ρ₁ → P i ρ₂ → P i (ρ₁ + ρ₂))
    (hsmul : ∀ i (r : ℂ) ρ, P i ρ → P i (r • ρ))
    (h : ∀ (i : ι) (c : W) (x : ∀ j, ∀ b, ((π j) b).KFinite) (m : JointLevi 𝕜 B),
      P i (slotRealization Θ i c (fun j => PiTensorProduct.tprod ℂ (x j)) m)) :
    ∀ i c w m, P i (slotRealization Θ i c w m) := by
  intro i c w m
  suffices H : ∀ s : Finset ι, ∀ w : ∀ j, LeviCoefficients (π j),
      (∀ j ∉ s, ∃ x, w j = PiTensorProduct.tprod ℂ x) → P i (slotRealization Θ i c w m) from
    H Finset.univ w fun j hj => absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w hw
    choose x hx using fun j => hw j (Finset.notMem_empty j)
    have hw' : w = fun j => PiTensorProduct.tprod ℂ (x j) := funext hx
    subst hw'
    exact h i c x m
  | insert j s hj ih =>
    intro w hw
    by_cases hji : j = i
    · subst hji
      rw [slotRealization_congr Θ j c (w' := Function.update w j (PiTensorProduct.tprod ℂ 0))
        (m' := m) (fun k hk => (Function.update_of_ne hk _ _).symm) (fun _ _ => rfl)]
      refine ih _ fun k hk => ?_
      by_cases hkj : k = j
      · subst hkj
        exact ⟨0, Function.update_self _ _ _⟩
      · rw [Function.update_of_ne hkj]
        exact hw k (by simp [hkj, hk])
    · have key : ∀ y : LeviCoefficients (π j),
          P i (slotRealization Θ i c (Function.update w j y) m) := by
        intro y
        induction y using PiTensorProduct.induction_on with
        | smul_tprod r x =>
          rw [slotRealization_update_smul Θ hji]
          refine hsmul i r _ (ih _ fun k hk => ?_)
          by_cases hkj : k = j
          · subst hkj
            exact ⟨x, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne hkj]
            exact hw k (by simp [hkj, hk])
        | add y z hy hz =>
          rw [slotRealization_update_add Θ hji]
          exact hadd i _ _ hy hz
      simpa using key (w j)

/-- A linear map `Θ` on joint coefficients has *moderate slot growth with exponent `c₀`* if every
slot map of `Θ`, at every place `i`, for every vector `c` of `W`, all fixed coefficient vectors `w`
and every fixed joint Levi point `m`, has moderate growth with exponent `c₀`. This is the hypothesis
on `Θ` of `exists_isSlotIntegrable`. -/
def IsModerateJoint (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (c₀ : ℝ) : Prop :=
  ∀ (i : ι) (c : W) (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B),
    IsModerateRealization (slotRealization Θ i c w m) c₀

end JointReduction

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic InfinitePlaceFamily NumberField Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean ArchimedeanGL RankinSelbergGlobal

open private normalizedDeterminantAbs_height_le from
  Langlands.Representation.NormalizedIntertwining.Archimedean.InducedHeightGrowth

universe u

open scoped Classical

variable {F : Type u} [Field F] [NumberField F]

/-- The idelic absolute value of the determinant of an element inserted at one infinite place is
the normalized absolute value of its determinant at that place. -/
theorem absDet_inclusion {n : ℕ} (i : Index F) (a : Langlands.GeneralLinear n (placeField i)) :
    absDet F n ((placeModel i).inclusion n a) =
      (((normalizedDeterminantAbs (placeField i) n a : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [normalizedDeterminantAbs_apply]
  cases i with
  | inl v =>
    have h := RealPlaceNormPowerTwist.determinantNorm_ofInfinite_realPlaceGL (F := F) n v a
    refine h.trans ?_
    simp [Real.norm_eq_abs]
  | inr v =>
    have he : GeneralLinearGroupPoints.adelicEquiv F n (complexPlacePoint F n v a) =
        AdelicGL.ofInfinite F n ((archimedeanGLCoordinates F n).symm (complexPlaceGL F n v a)) := by
      simp only [complexPlacePoint, adelicPoint, MulEquiv.apply_symm_apply,
        AdelicGL.pair_eq_ofInfinite_mul_ofFinite, map_one, mul_one]
    have h := ComplexPlaceAnalytic.detNorm_complexPlacePoint F n v a
    rw [detNorm, he] at h
    refine h.trans ?_
    simp [Complex.finrank_real_complex]

private theorem rpow_le_of_le_of_inv_le {y X β : ℝ} (hy : 0 < y) (h₁ : y ≤ X) (h₂ : y⁻¹ ≤ X) :
    y ^ β ≤ X ^ |β| := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    exact Real.rpow_le_rpow hy.le h₁ hβ
  · have he : y ^ β = y⁻¹ ^ (-β) := by
      rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg]
    rw [abs_of_nonpos hβ, he]
    exact Real.rpow_le_rpow (inv_nonneg.2 hy.le) h₂ (neg_nonneg.2 hβ)

private theorem finrank_placeField_le_two (i : Index F) : Module.finrank ℝ (placeField i) ≤ 2 := by
  cases i with
  | inl v => change Module.finrank ℝ ℝ ≤ 2; simp
  | inr v => change Module.finrank ℝ ℂ ≤ 2; simp [Complex.finrank_real_complex]

private theorem normalizedDeterminantAbs_le {n : ℕ} (i : Index F)
    (a : Langlands.GeneralLinear n (placeField i)) :
    (((normalizedDeterminantAbs (placeField i) n a : ℝ≥0ˣ) : ℝ≥0) : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 *
        Langlands.Archimedean.unitHeight a ^ (2 * n) := by
  have hcard : (1 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)) :=
    Nat.one_le_cast.mpr Fintype.card_pos
  have hH : 1 ≤ Langlands.Archimedean.unitHeight a := Langlands.Archimedean.one_le_unitHeight a
  refine (normalizedDeterminantAbs_height_le a le_rfl).trans (mul_le_mul
    (pow_le_pow_right₀ hcard (finrank_placeField_le_two i))
    (pow_le_pow_right₀ hH (by
      have := finrank_placeField_le_two i
      rw [mul_comm 2 n]
      exact Nat.mul_le_mul_left n this))
    (pow_nonneg (zero_le_one.trans hH) _) (pow_nonneg (zero_le_one.trans hcard) _))

/-- Real powers of the determinant absolute value at one infinite place are bounded by powers of
the height. -/
theorem absDet_rpow_inclusion_le {n : ℕ} (i : Index F) (β : ℝ)
    (a : Langlands.GeneralLinear n (placeField i)) :
    absDet F n ((placeModel i).inclusion n a) ^ β ≤
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2) ^ |β| *
        Langlands.Archimedean.unitHeight a ^ ((2 * n : ℕ) * |β|) := by
  have hpos : 0 < absDet F n ((placeModel i).inclusion n a) := absDet_pos F n _
  have hK : (0 : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 := by positivity
  have hH : 0 ≤ Langlands.Archimedean.unitHeight a :=
    zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight a)
  have h₁ := normalizedDeterminantAbs_le i a
  have h₂ : (absDet F n ((placeModel i).inclusion n a))⁻¹ ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2 *
        Langlands.Archimedean.unitHeight a ^ (2 * n) := by
    have h := normalizedDeterminantAbs_le i a⁻¹
    rw [Langlands.Archimedean.unitHeight_inv, map_inv, Units.val_inv_eq_inv_val,
      NNReal.coe_inv] at h
    rw [absDet_inclusion]
    exact h
  rw [← absDet_inclusion] at h₁
  refine (rpow_le_of_le_of_inv_le hpos h₁ h₂).trans (le_of_eq ?_)
  rw [Real.mul_rpow hK (pow_nonneg hH _)]
  congr 1
  rw [← Real.rpow_natCast (Langlands.Archimedean.unitHeight a), ← Real.rpow_mul hH]

/-- One exponent bounds all one-place slices `placeSlot` of a cuspidal realization by a power of
the height; the constant depends on the vector, the place and the fixed entries at the other
places. -/
theorem exists_placeSlot_bound {r : ℕ} [CompactSpace (AdeleQuotient F)]
    (T : CuspidalOperatorRealization F r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (i : Index F)
      (y : ∀ j : Index F, Langlands.GeneralLinear (r + 1) (placeField j))
      (v : T.realization.Space), ∃ C : ℝ, ∀ g,
        ‖placeSlot T.realization i y v g‖ ≤ C * Langlands.Archimedean.unitHeight g ^ c := by
  obtain ⟨χ, hχ, -⟩ := T.realization.existsUnique_hasCentralCharacter T.irreducible
  obtain ⟨β, hβ⟩ := CuspCentralBound.exists_norm_evaluate_le_rpow (Nat.succ_ne_zero r)
    T.realization T.cuspidal χ hχ
  have hc : (0 : ℝ) ≤ ((2 * (r + 1) : ℕ) : ℝ) * |β| :=
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg β)
  refine ⟨((2 * (r + 1) : ℕ) : ℝ) * |β|, hc, fun i y v => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hβ v
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((Fintype.card (Equiv.Perm (Fin (r + 1))) : ℝ) ^ 2) ^ |β| :=
    ⟨_, rfl⟩
  have hD : 0 ≤ absDet F (r + 1) (jointInclusion (r + 1) (Function.update y i 1)) ^ β :=
    Real.rpow_nonneg (absDet_pos F (r + 1) _).le β
  refine ⟨C * absDet F (r + 1) (jointInclusion (r + 1) (Function.update y i 1)) ^ β * K,
    fun g => ?_⟩
  have hx : jointInclusion (r + 1) (Function.update y i g) =
      (placeModel i).inclusion (r + 1) g * jointInclusion (r + 1) (Function.update y i 1) :=
    jointInclusion_update (r + 1) y i g
  have hA : absDet F (r + 1) (jointInclusion (r + 1) (Function.update y i g)) ^ β =
      absDet F (r + 1) ((placeModel i).inclusion (r + 1) g) ^ β *
        absDet F (r + 1) (jointInclusion (r + 1) (Function.update y i 1)) ^ β := by
    rw [← Real.mul_rpow (absDet_pos F (r + 1) _).le (absDet_pos F (r + 1) _).le, ← absDet_mul,
      ← hx]
  have h₁ : ‖placeSlot T.realization i y v g‖ ≤
      C * absDet F (r + 1) (jointInclusion (r + 1) (Function.update y i g)) ^ β := hC _
  have h₂ := absDet_rpow_inclusion_le i β g
  rw [← hK] at h₂
  refine h₁.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left (le_of_eq_of_le hA
    (mul_le_mul_of_nonneg_right h₂ hD)) hC0) ?_)
  ring

/-- A height bound with exponent `c` implies one with any larger exponent. -/
theorem exists_bound_rpow_mono {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {f : Langlands.GeneralLinear n 𝕜 → ℂ} {c c' : ℝ} (hcc : c ≤ c')
    (h : ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C * Langlands.Archimedean.unitHeight g ^ c) :
    ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C * Langlands.Archimedean.unitHeight g ^ c' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun g => (hC g).trans ?_⟩
  have hH := Langlands.Archimedean.one_le_unitHeight g
  calc C * Langlands.Archimedean.unitHeight g ^ c
      ≤ max C 0 * Langlands.Archimedean.unitHeight g ^ c :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (zero_le_one.trans hH) _)
    _ ≤ max C 0 * Langlands.Archimedean.unitHeight g ^ c' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hcc) (le_max_right _ _)

section Joint

attribute [local instance] jointRationalGroup jointContinuousGroup jointSmoothGroup jointFormsGroup
  jointStableGroup jointSpaceGroup jointFiniteGroup

variable [CompactSpace (AdeleQuotient F)]

/-- One exponent bounds the one-place slots `cuspSlot` of the cusp forms of `T`, for all block
models, places, finite parts and fixed entries. -/
theorem exists_cuspSlot_bound {r : ℕ} (T : CuspidalOperatorRealization F r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ρ : ∀ i : Index F, Block (placeField i) (r + 1))
      (e : ∀ i, (ρ i).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
      (a : T.finiteInfiniteDecomposition.finite.toSubmodule) (x : ∀ j, (ρ j).KFinite)
      (i : Index F) (y : ∀ j : Index F, Langlands.GeneralLinear (r + 1) (placeField j))
      (u : (ρ i).KFinite), ∃ C : ℝ, ∀ g,
        ‖cuspSlot T e a x i y u g‖ ≤ C * Langlands.Archimedean.unitHeight g ^ c := by
  obtain ⟨c, hc, h⟩ := exists_placeSlot_bound T
  refine ⟨c, hc, fun ρ e a x i y u => ?_⟩
  obtain ⟨C, hC⟩ :=
    h i y (blockTensorEquiv T e (a ⊗ₜ PiTensorProduct.tprod ℂ (Function.update x i u)))
  refine ⟨C, fun g => ?_⟩
  have hu := congrFun (cuspSlot_apply T e a x i y u) g
  rw [hu]
  exact hC g

/-- **Moderate growth of the cusp-form joint realization.** There is one exponent `c₀` such that,
for all block models of a pair of cusp forms, every slot map of the joint realization
`cuspidalJointRealization` has moderate growth with exponent `c₀`. -/
theorem exists_isModerate_cuspidalJoint {r t : ℕ} (T₀ : CuspidalOperatorRealization F r)
    (T₁ : CuspidalOperatorRealization F t) :
    ∃ c₀ : ℝ, ∀ (π : ∀ i : Index F, Blocks (placeField i) (blockShape r t))
      (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T₀.placeDensityModels.subspace i)
      (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] T₁.placeDensityModels.subspace i),
      IsModerateJoint (cuspidalJointRealization e₀ e₁) c₀ := by
  have H₀ := exists_cuspSlot_bound T₀
  have H₁ := exists_cuspSlot_bound T₁
  obtain ⟨c₀', H₀⟩ := H₀
  obtain ⟨c₁', H₁⟩ := H₁
  have hc₀' := H₀.1
  have h₀ := H₀.2
  have h₁ := H₁.2
  refine ⟨max c₀' c₁' * (blockShape r t).length, fun π e₀ e₁ => ?_⟩
  unfold IsModerateJoint
  refine slotRealization_of_tprod
    (P := fun _ ρ => IsModerateRealization ρ (max c₀' c₁' * (blockShape r t).length))
    (fun _ _ _ h h' => h.add h') (fun _ r _ h => h.smul r) ?_
  intro i c x m
  show IsModerateRealization _ _
  induction c using TensorProduct.inductionOn with
  | add c c' hc hc' =>
    have h := slotRealization_add (cuspidalJointRealization e₀ e₁) i c c'
      (fun j => PiTensorProduct.tprod ℂ (x j)) m
    rw [h]
    exact hc.add hc'
  | tmul a₀ a₁ =>
    have h := slotRealization_cuspidalJoint e₀ e₁ i a₀ a₁ x m
    rw [h]
    refine isModerateRealization_productRealization _ (le_max_of_le_left hc₀') fun b => ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0) b
    · exact fun u => exists_bound_rpow_mono (le_max_left _ _)
        (h₀ (fun j => π j (0 : Fin 2)) e₀ a₀ (fun j => x j (0 : Fin 2)) i
          (fun j => m j (0 : Fin 2)) u)
    · exact fun u => exists_bound_rpow_mono (le_max_right _ _)
        (h₁ (fun j => π j (1 : Fin 2)) e₁ a₁ (fun j => x j (1 : Fin 2)) i
          (fun j => m j (1 : Fin 2)) u)

end Joint

end Langlands.Global.CuspidalPairEisenstein
