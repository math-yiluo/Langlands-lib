import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Global.InfinitePlaceLeviIwasawaBaseChange
import Mathlib.Analysis.Matrix.Spectrum

/-! # Maximal compactness of the Harris compact subgroups

In the archimedean matrix model of Harris's unitary group, `K_c` (`harrisUnitaryCompact`) is a
maximal compact subgroup of the norm-one group `G¹` (`harrisUnitaryCompact_isMaximalCompact`).
When all multipliers are positive, the compact part `K_∞ ∩ ker ν` of the stabilizer `K_∞` of
Harris's homomorphism (`harrisCompactPart`) is a maximal compact subgroup of the similitude group
(`harrisCompactPart_isMaximalCompact`).

The argument is the one behind the Cartan decomposition: an element `g` of a compact group
containing `K_c` yields the positive definite matrices `g_iᴴ g_i` inside the same compact group,
and a positive definite matrix all of whose powers and inverse powers stay in a compact set is
the identity (`matrix_eq_one_of_posDef_of_pow_mem`).

See `HarrisUnitaryMaximalCompact.md`.
-/

noncomputable section

open Set Topology
open scoped Matrix ComplexOrder

set_option autoImplicit false

namespace Langlands.Shimura

/-- A positive real number all of whose powers times `c > 0` stay below `C` is at most one. -/
theorem le_one_of_forall_pow_mul_le {x c C : ℝ} (hc : 0 < c) (h : ∀ k : ℕ, x ^ k * c ≤ C) :
    x ≤ 1 := by
  by_contra hx
  push Not at hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / c) hx
  have h' := h k
  rw [div_lt_iff₀ hc] at hk
  linarith

/-- **Positive definite matrices with bounded powers.** If `P` is positive definite with inverse
`Q`, and all powers `P ^ k` and `Q ^ k` lie in one compact set, then `P = 1`. -/
theorem matrix_eq_one_of_posDef_of_pow_mem {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : P.PosDef)
    (hPQ : P * Q = 1) {S : Set (Matrix (Fin m) (Fin m) ℂ)} (hS : IsCompact S)
    (hPS : ∀ k : ℕ, P ^ k ∈ S) (hQS : ∀ k : ℕ, Q ^ k ∈ S) : P = 1 := by
  classical
  have hH : P.IsHermitian := hP.isHermitian
  have hQP : Q * P = 1 := _root_.mul_eq_one_comm.mp hPQ
  have heig : ∀ j, hH.eigenvalues j = 1 := by
    intro j
    let v : Fin m → ℂ := ⇑(hH.eigenvectorBasis j)
    let μ : ℝ := hH.eigenvalues j
    have hμ : 0 < μ := hP.eigenvalues_pos j
    have hv : P *ᵥ v = μ • v := hH.mulVec_eigenvectorBasis j
    have hvP : ∀ k : ℕ, P ^ k *ᵥ v = (μ ^ k) • v := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, one_smul, Matrix.one_mulVec]
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
    have hvQ1 : Q *ᵥ v = μ⁻¹ • v := by
      have h1 : v = μ • (Q *ᵥ v) := by
        conv_lhs => rw [← Matrix.one_mulVec v, ← hQP, ← Matrix.mulVec_mulVec, hv]
        rw [Matrix.mulVec_smul]
      rw [h1, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, ← h1]
    have hvQ : ∀ k : ℕ, Q ^ k *ᵥ v = (μ⁻¹ ^ k) • v := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, one_smul, Matrix.one_mulVec]
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hvQ1, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
    -- a nonzero coordinate of the eigenvector
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply (hH.eigenvectorBasis).orthonormal.ne_zero j
      ext a
      exact hall a
    have hcont : Continuous fun X : Matrix (Fin m) (Fin m) ℂ => (X *ᵥ v) a :=
      (continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hcont.continuousOn
    have hva : 0 < ‖v a‖ := norm_pos_iff.mpr ha
    have hP1 : μ ≤ 1 := by
      refine le_one_of_forall_pow_mul_le (C := C) hva fun k => ?_
      have h := hC _ (hPS k)
      rw [hvP k, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ.le k)] at h
      exact h
    have hQ1 : μ⁻¹ ≤ 1 := by
      refine le_one_of_forall_pow_mul_le (C := C) hva fun k => ?_
      have h := hC _ (hQS k)
      rw [hvQ k, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ.le) k)] at h
      exact h
    have hge : 1 ≤ μ := by
      rwa [inv_le_one₀ hμ] at hQ1
    exact le_antisymm hP1 hge
  have hdiag : (RCLike.ofReal ∘ hH.eigenvalues : Fin m → ℂ) = fun _ => 1 := by
    funext j
    simp only [Function.comp_apply, heig j, RCLike.ofReal_one]
  calc P = _ := hH.spectral_theorem
    _ = 1 := by rw [hdiag, Matrix.diagonal_one, _root_.map_one]

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → B)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "G₁" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "Gℝ" => HarrisRealGroup n I d

/-- The matrix at the index `i` of an element of the norm-one group. -/
def harrisUnitaryComponent (i : I) : G₁ →* B :=
  (Pi.evalMonoidHom (fun _ : I => B) i).comp
    ((Units.coeHom M).comp (HarrisUnitaryGroup n I d).subtype)

theorem continuous_harrisUnitaryComponent (i : I) :
    Continuous (harrisUnitaryComponent (n := n) (d := d) i) :=
  (continuous_apply i).comp (Units.continuous_val.comp continuous_subtype_val)

/-- The signature matrix of the factor at `i`. -/
def harrisSignature (i : I) : B :=
  signatureMatrix n (if i = d then n - 1 else n)

theorem harrisSignature_sq (i : I) : harrisSignature (n := n) (d := d) i *
    harrisSignature (n := n) (d := d) i = 1 :=
  signatureMatrix_sq n _

theorem star_harrisSignature (i : I) :
    star (harrisSignature (n := n) (d := d) i) = harrisSignature (n := n) (d := d) i :=
  signatureMatrix_star n _

/-- The involution at the index `i` is `X ↦ J_i Xᴴ J_i`. -/
theorem harrisArchimedeanInvolution_apply_apply (X : M) (i : I) :
    (σ) X i = harrisSignature (n := n) (d := d) i * star (X i) *
      harrisSignature (n := n) (d := d) i :=
  rfl

/-- **The inverse of a norm-one element** at the index `i` is `J_i g_iᴴ J_i`. -/
theorem harrisUnitary_inv_apply (g : G₁) (i : I) :
    (((g : Mˣ)⁻¹ : Mˣ) : M) i =
      harrisSignature (n := n) (d := d) i * star (((g : Mˣ) : M) i) *
        harrisSignature (n := n) (d := d) i := by
  have hg : ((g : Mˣ) : M) * (σ) (g : Mˣ) = 1 := ((σ).mem_unitary_iff _).mp g.property
  rw [Units.inv_eq_of_mul_eq_one_right hg]
  rfl

/-- The element `(J_i)_i` of the norm-one group. -/
def harrisSignatureElement : G₁ :=
  ⟨{ val := fun i => harrisSignature (n := n) (d := d) i
     inv := fun i => harrisSignature (n := n) (d := d) i
     val_inv := funext fun i => harrisSignature_sq i
     inv_val := funext fun i => harrisSignature_sq i }, by
    rw [(σ).mem_unitary_iff]
    funext i
    change harrisSignature (n := n) (d := d) i * ((σ) (fun i => harrisSignature i) i) = 1
    rw [harrisArchimedeanInvolution_apply_apply, star_harrisSignature, ← mul_assoc,
      ← mul_assoc, harrisSignature_sq, one_mul, harrisSignature_sq]⟩

theorem harrisSignatureElement_mem : harrisSignatureElement (n := n) (d := d) ∈ Kc := by
  rw [mem_harrisUnitaryCompact_iff]
  intro i
  change harrisSignature (n := n) (d := d) i * star (harrisSignature i) = 1
  rw [star_harrisSignature, harrisSignature_sq]

/-- The component of `J g⁻¹ J g` at `i` is `g_iᴴ g_i`. -/
theorem harrisUnitaryComponent_conj_inv_mul (g : G₁) (i : I) :
    harrisUnitaryComponent i (harrisSignatureElement * g⁻¹ * harrisSignatureElement * g) =
      star (harrisUnitaryComponent i g) * harrisUnitaryComponent i g := by
  rw [_root_.map_mul, _root_.map_mul, _root_.map_mul]
  change harrisSignature (n := n) (d := d) i * (((g : Mˣ)⁻¹ : Mˣ) : M) i *
      harrisSignature i * ((g : Mˣ) : M) i = star (((g : Mˣ) : M) i) * ((g : Mˣ) : M) i
  rw [harrisUnitary_inv_apply]
  simp only [← mul_assoc, harrisSignature_sq, one_mul]
  rw [mul_assoc (star _), harrisSignature_sq, mul_one]

theorem isUnit_harrisUnitaryComponent (g : G₁) (i : I) : IsUnit (harrisUnitaryComponent i g) :=
  (Units.map (Pi.evalMonoidHom (fun _ : I => B) i) (g : Mˣ)).isUnit

/-- **`K_c` is maximal compact in `G¹`.** -/
theorem harrisUnitaryCompact_maximal (L : Subgroup G₁) (hL : IsCompact (L : Set G₁))
    (hle : Kc ≤ L) : L = Kc := by
  refine le_antisymm (fun g hg => ?_) hle
  rw [mem_harrisUnitaryCompact_iff]
  intro i
  let s : G₁ := harrisSignatureElement
  have hs : s ∈ L := hle harrisSignatureElement_mem
  let p : G₁ := s * g⁻¹ * s * g
  have hp : p ∈ L := L.mul_mem (L.mul_mem (L.mul_mem hs (L.inv_mem hg)) hs) hg
  let U := harrisUnitaryComponent i g
  have hpi : harrisUnitaryComponent i p = star U * U := harrisUnitaryComponent_conj_inv_mul g i
  have hPD : (star U * U).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self U
      (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_harrisUnitaryComponent g i))
  have hPQ : harrisUnitaryComponent i p * harrisUnitaryComponent i p⁻¹ = 1 := by
    rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
  have hS : IsCompact (harrisUnitaryComponent i '' (L : Set G₁)) :=
    hL.image (continuous_harrisUnitaryComponent i)
  have hPD' : (harrisUnitaryComponent i p).PosDef := by rw [hpi]; exact hPD
  have h1 := matrix_eq_one_of_posDef_of_pow_mem hPD' hPQ hS
    (fun k => ⟨p ^ k, L.pow_mem hp k, _root_.map_pow _ _ _⟩)
    (fun k => ⟨p⁻¹ ^ k, L.pow_mem (L.inv_mem hp) k, _root_.map_pow _ _ _⟩)
  rw [hpi] at h1
  exact _root_.mul_eq_one_comm.mp h1

theorem harrisUnitaryCompact_isMaximalCompact :
    Langlands.CompactIwasawa.IsMaximalCompact (harrisUnitaryCompact n I d) :=
  ⟨isCompact_harrisUnitaryCompact, harrisUnitaryCompact_maximal⟩

/-! ### The similitude group -/

/-- **The compact part of `K_∞`**: the elements of the stabilizer of Harris's homomorphism with
multiplier one. -/
def harrisCompactPart : Subgroup Gℝ :=
  harrisKInfinity n I d ⊓ (σ).multiplier.ker

theorem mem_harrisCompactPart_iff (g : Gℝ) :
    g ∈ harrisCompactPart (n := n) (I := I) (d := d) ↔
      g ∈ harrisKInfinity n I d ∧ (σ).multiplier g = 1 :=
  Iff.rfl

theorem continuous_unitaryInclusion : Continuous (σ).unitaryInclusion :=
  Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _

/-- An element of multiplier one is the image of a norm-one element. -/
theorem exists_unitaryInclusion_eq {g : Gℝ} (hg : (σ).multiplier g = 1) :
    ∃ g₁ : G₁, (σ).unitaryInclusion g₁ = g := by
  have hsim := ((σ).mem_similitudes_iff g.1).mp g.2
  have hν : g.1.2 = 1 := hg
  refine ⟨⟨g.1.1, ?_⟩, ?_⟩
  · rw [(σ).mem_unitary_iff]
    rw [hsim, hν, Units.val_one, _root_.map_one]
  · apply Subtype.ext
    exact Prod.ext rfl hν.symm

theorem harrisCompactPart_eq_map :
    harrisCompactPart (n := n) (I := I) (d := d) =
      (harrisUnitaryCompact n I d).map (σ).unitaryInclusion := by
  ext g
  constructor
  · rintro ⟨hK, hν⟩
    obtain ⟨g₁, rfl⟩ := exists_unitaryInclusion_eq hν
    exact ⟨g₁, hK, rfl⟩
  · rintro ⟨g₁, hg₁, rfl⟩
    exact ⟨hg₁, rfl⟩

theorem isCompact_harrisCompactPart :
    IsCompact (harrisCompactPart (n := n) (I := I) (d := d) : Set Gℝ) := by
  rw [harrisCompactPart_eq_map, Subgroup.coe_map]
  exact isCompact_harrisUnitaryCompact.image continuous_unitaryInclusion

/-- A positive real number whose integer powers stay in a compact set is one. -/
theorem eq_one_of_pos_of_zpow_mem {x : ℝ} (hx : 0 < x) {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ k : ℕ, x ^ k ∈ S) (h' : ∀ k : ℕ, x⁻¹ ^ k ∈ S) : x = 1 := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  have h1 : x ≤ 1 := le_one_of_forall_pow_mul_le (C := C) one_pos fun k => by
    have := hC _ (h k)
    rw [mul_one]
    exact (le_abs_self _).trans this
  have h2 : x⁻¹ ≤ 1 := le_one_of_forall_pow_mul_le (C := C) one_pos fun k => by
    have := hC _ (h' k)
    rw [mul_one]
    exact (le_abs_self _).trans this
  exact le_antisymm h1 (by rwa [inv_le_one₀ hx] at h2)

/-- **The compact part of `K_∞` is maximal compact** in the similitude group when all
multipliers are positive. -/
theorem harrisCompactPart_maximal (hpos : ∀ g : Gℝ, 0 < ((σ).multiplier g : ℝ))
    (L : Subgroup Gℝ) (hL : IsCompact (L : Set Gℝ))
    (hle : harrisCompactPart (n := n) (I := I) (d := d) ≤ L) :
    L = harrisCompactPart (n := n) (I := I) (d := d) := by
  -- the multiplier is one on `L`
  have hν : ∀ g ∈ L, (σ).multiplier g = 1 := by
    intro g hg
    have hc : Continuous fun x : Gℝ => ((σ).multiplier x : ℝ) :=
      Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)
    apply Units.ext
    exact eq_one_of_pos_of_zpow_mem (hpos g) (hL.image hc)
      (fun k => ⟨g ^ k, L.pow_mem hg k, by
        show ((σ).multiplier (g ^ k) : ℝ) = _
        rw [_root_.map_pow, Units.val_pow_eq_pow_val]⟩)
      (fun k => ⟨g⁻¹ ^ k, L.pow_mem (L.inv_mem hg) k, by
        show ((σ).multiplier (g⁻¹ ^ k) : ℝ) = _
        rw [_root_.map_pow, _root_.map_inv, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]⟩)
  let L₁ : Subgroup G₁ := L.comap (σ).unitaryInclusion
  have hind : Topology.IsInducing (σ).unitaryInclusion := by
    refine Topology.IsInducing.of_comp continuous_unitaryInclusion
      (continuous_fst.comp continuous_subtype_val) ?_
    exact Topology.IsInducing.subtypeVal
  have hL₁ : IsCompact (L₁ : Set G₁) := by
    rw [hind.isCompact_iff, Subgroup.coe_comap, Set.image_preimage_eq_of_subset]
    · exact hL
    · intro g hg
      exact exists_unitaryInclusion_eq (hν g hg)
  have hle₁ : Kc ≤ L₁ := fun k hk => hle ⟨hk, rfl⟩
  have heq := harrisUnitaryCompact_maximal L₁ hL₁ hle₁
  refine le_antisymm (fun g hg => ?_) hle
  obtain ⟨g₁, rfl⟩ := exists_unitaryInclusion_eq (hν g hg)
  have hg₁ : g₁ ∈ Kc := heq ▸ (show g₁ ∈ L₁ from hg)
  exact ⟨hg₁, rfl⟩

theorem harrisCompactPart_isMaximalCompact (hpos : ∀ g : Gℝ, 0 < ((σ).multiplier g : ℝ)) :
    Langlands.CompactIwasawa.IsMaximalCompact (harrisCompactPart (n := n) (I := I) (d := d)) :=
  ⟨isCompact_harrisCompactPart, harrisCompactPart_maximal hpos⟩

end Langlands.Shimura
