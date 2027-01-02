import Langlands.Endoscopy.MW.TwistedCentralizer
import Langlands.Stabilization.Coefficient.SemisimpleCentralizerProof

/-! # A common self-adjoint realization of a group and a twisted centralizer -/

noncomputable section
set_option autoImplicit false

open Matrix MvPolynomial NormedSpace Langlands.LinearLieGroup
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers
open Langlands.Group.CompactMatrixZariski Langlands.Group.SelfAdjointIdentityComponent
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.OutKernel
open Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Elliptic
open Langlands.Stabilization.Coefficient.SemisimpleCentralizerProof

namespace Langlands.Endoscopy.MW

/-- A normal subgroup of unipotents becomes trivial in self-adjoint coordinates. -/
private theorem trivial_of_selfAdjoint_conj {n : ℕ} (C J : Subgroup (ComplexGL n))
    (c : ComplexGL n) (hCmem : ∀ g, g ∈ C ↔ c * g * c⁻¹ ∈ J)
    (hJ : ∀ g ∈ J, star g ∈ J) : NoNormalUnipotents C := by
  intro M hM hu
  let M' : Subgroup (ComplexGL n) := (M.map C.subtype).map (MulAut.conj c).toMonoidHom
  have hM'G : M' ≤ J := by
    rintro _ ⟨_, ⟨g, -, rfl⟩, rfl⟩
    exact (hCmem g).mp g.2
  have hnorm : ∀ h ∈ J, ∀ y ∈ M', h * y * h⁻¹ ∈ M' := by
    rintro h hh _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hk : c⁻¹ * h * c ∈ C := by
      rw [hCmem]
      have e : c * (c⁻¹ * h * c) * c⁻¹ = h := by group
      rw [e]
      exact hh
    let k : C := ⟨c⁻¹ * h * c, hk⟩
    refine ⟨((k * g * k⁻¹ : C) : ComplexGL n), ⟨k * g * k⁻¹, hM.conj_mem g hg k, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype,
      Subgroup.coe_mul, Subgroup.coe_inv, k]
    group
  have hu' : ∀ y ∈ M', IsNilpotent ((y : Matrix (Fin n) (Fin n) ℂ) - 1) := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := hu g hg
    refine ⟨k, ?_⟩
    have e : (((MulAut.conj c).toMonoidHom (C.subtype g) : ComplexGL n) :
        Matrix (Fin n) (Fin n) ℂ) - 1 =
        (c : Matrix (Fin n) (Fin n) ℂ) * (g.val.val - 1) * ((c⁻¹ : ComplexGL n) :
          Matrix (Fin n) (Fin n) ℂ) := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype,
        Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e, Units.conj_pow, hk, mul_zero, zero_mul]
  have h := DualModelConstruction.eq_one_of_unipotent_normalized J
    (hasStableComplements_of_star_mem J hJ)
    M' hM'G hnorm hu'
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  apply Subtype.ext
  have hg1 := h _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype] at hg1
  have e : (g : ComplexGL n) = c⁻¹ * (c * g * c⁻¹) * c := by group
  rw [e, hg1, Subgroup.coe_one, mul_one, inv_mul_cancel]

open scoped Matrix.Norms.Operator

private theorem finite_replacement {n : ℕ} (H : Subgroup (ComplexGL n))
    (hHP : IsPolynomiallyDefined H) (hconn : IsConnected (H : Set (ComplexGL n)))
    (s : ComplexGL n) (hsG : ∀ g ∈ H, s * g * s⁻¹ ∈ H)
    (hs : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    ∃ (d : ComplexGL n) (m : ℕ), 0 < m ∧ d ^ m = 1 ∧
      (∀ g ∈ H, d * g * d⁻¹ ∈ H) ∧
      ∀ X : Matrix (Fin n) (Fin n) ℂ, Commute X d.val ↔ Commute X s.val := by
  have hHc : IsClosed (H : Set (ComplexGL n)) := Langlands.Group.Mostow.isClosed_of_isPolynomiallyDefined H hHP
  have hHi : ∀ X ∈ lieSubmodule H hHc, Complex.I • X ∈ lieSubmodule H hHc :=
    fun X hX => smul_I_mem_lieSubmodule H hHP hHc X hX
  -- Replace the twisting matrix by a finite-order normalizer with the same commutant.
  obtain ⟨d₀, m, hm, hdm, ⟨N, a', hd₀⟩, hcomm₀⟩ := exists_finiteOrder_replacement hs
  have hsL : ∀ X ∈ lieSubmodule H hHc, conjLin s X ∈ lieSubmodule H hHc :=
    fun X hX => conjLin_mem_lieSubmodule hHc hsG hX
  have hd₀L : ∀ X ∈ lieSubmodule H hHc, conjLin d₀ X ∈ lieSubmodule H hHc :=
    fun X hX => conjLin_mem_of_sum hHi hsL hd₀ hX
  have hd₀G : ∀ g ∈ H, d₀ * g * d₀⁻¹ ∈ H := fun g hg =>
    conj_mem_of_conjLin_mem hHc hconn hd₀L hg
  have hsum : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      Commute X (s : Matrix (Fin n) (Fin n) ℂ) →
        conjLin d₀ X = (∑ k ∈ Finset.range N, a' k) • X := by
    intro X hX
    rw [hd₀, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [OutFiniteTorus.conjLin_eq_of_commute'
      (by rw [Units.val_pow_eq_pow_val]; exact hX.pow_right k)]
  have h1 := hsum 1 (Commute.one_left _)
  rw [conjLin_apply, mul_one, Units.mul_inv] at h1
  have hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      Commute X (d₀ : Matrix (Fin n) (Fin n) ℂ) ↔
        Commute X (s : Matrix (Fin n) (Fin n) ℂ) := by
    intro X
    refine ⟨hcomm₀ X, fun hX => OutFiniteTorus.commute_of_conjLin_eq ?_⟩
    calc conjLin d₀ X = (∑ k ∈ Finset.range N, a' k) • X := hsum X hX
      _ = ((∑ k ∈ Finset.range N, a' k) • (1 : Matrix (Fin n) (Fin n) ℂ)) * X := by
        rw [smul_mul_assoc, one_mul]
      _ = X := by rw [← h1, one_mul]
  exact ⟨d₀, m, hm, hdm, hd₀G, hcomm⟩

private theorem common_coordinates {n : ℕ} (H : Subgroup (ComplexGL n))
    (hHP : IsPolynomiallyDefined H) (hconn : IsConnected (H : Set (ComplexGL n)))
    (hunip : NoNormalUnipotents H) (s : ComplexGL n)
    (hsG : ∀ g ∈ H, s * g * s⁻¹ ∈ H)
    (hs : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    ∃ (c : ComplexGL n) (Z : Subgroup (ComplexGL n)), SelfAdjointAfter c H ∧
      IsPolynomiallyDefined Z ∧ (∀ g ∈ Z, star g ∈ Z) ∧
      ∀ y, y ∈ Z ↔ c⁻¹ * y * c ∈ H ∧ s * (c⁻¹ * y * c) = c⁻¹ * y * c * s := by
  obtain ⟨d₀, m, hm, hdm, hd₀G, hcomm⟩ := finite_replacement H hHP hconn s hsG hs
  -- Use Mostow's theorem to put the ambient group in self-adjoint coordinates.
  obtain ⟨x₀, hx₀⟩ := Langlands.Group.Mostow.exists_conj_star_mem H hHP hconn hunip
  let G₁ : Subgroup (ComplexGL n) := H.comap (MulAut.conj x₀⁻¹).toMonoidHom
  have hmem1 : ∀ g, g ∈ G₁ ↔ x₀⁻¹ * g * x₀ ∈ H := fun g => by
    simp only [G₁, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  have hGs₁ : ∀ g ∈ G₁, star g ∈ G₁ := fun g hg => (hmem1 _).2 (hx₀ g ((hmem1 g).1 hg))
  have hGP₁ : IsPolynomiallyDefined G₁ := isPolynomiallyDefined_of_conj hHP x₀ hmem1
  have hGc₁ : IsClosed (G₁ : Set (ComplexGL n)) :=
    Langlands.Group.Mostow.isClosed_of_isPolynomiallyDefined G₁ hGP₁
  -- A further change of basis preserves the group and makes the replacement unitary.
  set d₁ := x₀ * d₀ * x₀⁻¹ with hd₁_def
  have hd₁G : ∀ g ∈ G₁, d₁ * g * d₁⁻¹ ∈ G₁ := by
    intro g hg
    rw [hmem1] at hg ⊢
    have e : x₀⁻¹ * (d₁ * g * d₁⁻¹) * x₀ = d₀ * (x₀⁻¹ * g * x₀) * d₀⁻¹ := by
      simp only [hd₁_def]
      group
    rw [e]
    exact hd₀G _ hg
  have hdm₁ : d₁ ^ m = 1 := by rw [hd₁_def, conj_pow, hdm, mul_one, mul_inv_cancel]
  obtain ⟨b, hbG, hbG', hbu⟩ := exists_normalizer_conj_unitary G₁ hGc₁ hGP₁ hGs₁ hm hdm₁ hd₁G
  set c := b⁻¹ * x₀ with hc_def
  have hmemc : ∀ g, g ∈ G₁ ↔ c⁻¹ * g * c ∈ H := by
    intro g
    have e : c⁻¹ * g * c = x₀⁻¹ * (b * g * b⁻¹) * x₀ := by simp only [hc_def]; group
    rw [e, ← hmem1]
    constructor
    · exact hbG g
    · intro h
      have h2 := hbG' _ h
      have e2 : b⁻¹ * (b * g * b⁻¹) * b = g := by group
      rwa [e2] at h2
  set d := b⁻¹ * d₁ * b with hd_def
  have hdc : d = c * d₀ * c⁻¹ := by simp only [hd_def, hd₁_def, hc_def]; group
  set s₂ := c * s * c⁻¹ with hs₂_def
  have hcomm₂ : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      Commute X (s₂ : Matrix (Fin n) (Fin n) ℂ) ↔ Commute X (d : Matrix (Fin n) (Fin n) ℂ) := by
    intro X
    rw [hs₂_def, hdc, UntwistedOutFiniteProof.commute_conj_iff,
      UntwistedOutFiniteProof.commute_conj_iff, hcomm]
  -- The centralizer of `s₂` is stable under conjugate transpose since `d` is unitary.
  let Z : Subgroup (ComplexGL n) := G₁ ⊓ Subgroup.centralizer {s₂}
  have hmemZ : ∀ y, y ∈ Z ↔ c⁻¹ * y * c ∈ H ∧ s * (c⁻¹ * y * c) = c⁻¹ * y * c * s := by
    intro y
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, hmemc, hs₂_def,
      UntwistedOutFiniteProof.conj_comm_iff]
  have hZs : ∀ g ∈ Z, star g ∈ Z := by
    intro g hg
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    refine ⟨hGs₁ g hg.1, Units.ext ?_⟩
    have hgd : Commute (g : Matrix (Fin n) (Fin n) ℂ) (d : Matrix (Fin n) (Fin n) ℂ) :=
      (hcomm₂ _).mp (congrArg Units.val hg.2)
    have h1 : Commute (g : Matrix (Fin n) (Fin n) ℂ)ᴴ (d : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      have := hgd.star_star
      rwa [star_eq_conjTranspose, star_eq_conjTranspose] at this
    rw [← coe_inv_of_mem_unitaryUnits (mem_unitaryUnits.2 hbu)] at h1
    have h3 := (hcomm₂ _).mpr (Commute.units_inv_right_iff.mp h1)
    rw [Units.val_mul, Units.val_mul, Units.coe_star, star_eq_conjTranspose]
    exact h3.eq
  have hZP : IsPolynomiallyDefined Z :=
    OutFiniteTorus.isPolynomiallyDefined_inf hGP₁ (isPolynomiallyDefined_centralizer {s₂})
  refine ⟨c, Z, ?_, hZP, hZs, hmemZ⟩
  intro g hg
  exact (hmemc _).mp (hGs₁ g ((hmemc g).mpr hg))

/-- Adapt the argument of `semisimpleCentralizer` using only the conjugation
inclusion, and retain the common conjugating matrix. -/
theorem twistedMatrixCentralizer : TwistedCentralizerStatement := by
  constructor
  · intro n H hH
    exact trivial_of_selfAdjoint_conj H H 1 (by simp only [one_mul, inv_one, mul_one, iff_self,
      implies_true]) hH
  intro n H hAlg hconn hunip s hsG hs C hC
  obtain ⟨c, Z, hH, hZP, hZs, hmemZ⟩ :=
    common_coordinates H (isPolynomiallyDefined_of_algebraic hAlg) hconn hunip s hsG hs
  have hG'P := isPolynomiallyDefined_identityComponent Z hZP hZs
  -- `C` is the conjugate by `c⁻¹` of the identity component of `Z`.
  let φ : ComplexGL n ≃ₜ ComplexGL n := (Homeomorph.mulLeft c).trans (Homeomorph.mulRight c⁻¹)
  have hφ : ∀ g, φ g = c * g * c⁻¹ := fun g => rfl
  have hF1 : (1 : ComplexGL n) ∈ {g : ComplexGL n | g ∈ H ∧ s * g = g * s} :=
    ⟨H.one_mem, by rw [mul_one, one_mul]⟩
  have hφF : φ '' {g : ComplexGL n | g ∈ H ∧ s * g = g * s} = (Z : Set (ComplexGL n)) := by
    ext y
    rw [SetLike.mem_coe, hmemZ]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [hφ]
      have e : c⁻¹ * (c * g * c⁻¹) * c = g := by group
      rw [e]
      exact hg
    · intro hy
      refine ⟨c⁻¹ * y * c, hy, ?_⟩
      rw [hφ]
      group
  have hφ1 : φ 1 = 1 := by rw [hφ, mul_one, mul_inv_cancel]
  have hkey : φ '' (C : Set (ComplexGL n)) = (identityComponent Z : Set (ComplexGL n)) := by
    rw [hC, φ.image_connectedComponentIn hF1, hφF, hφ1, coe_identityComponent,
      connectedComponentIn_eq_image Z.one_mem]
    rfl
  have hCmem : ∀ g, g ∈ C ↔ c * g * c⁻¹ ∈ identityComponent Z := by
    intro g
    show g ∈ (C : Set (ComplexGL n)) ↔ φ g ∈ (identityComponent Z : Set (ComplexGL n))
    rw [← hkey]
    exact φ.injective.mem_set_image.symm
  have hstar : ∀ g ∈ identityComponent Z, star g ∈ identityComponent Z :=
    fun _ hg => star_mem_identityComponent hZs hg
  refine ⟨algebraic_of_isPolynomiallyDefined (isPolynomiallyDefined_of_conj hG'P c⁻¹
    fun g => by rw [hCmem, inv_inv]),
    trivial_of_selfAdjoint_conj C (identityComponent Z) c hCmem hstar, c, hH, ?_⟩
  · intro g hg
    have hc' (x : ComplexGL n) : c⁻¹ * x * c ∈ C ↔ x ∈ identityComponent Z := by
      rw [hCmem, show c * (c⁻¹ * x * c) * c⁻¹ = x by group]
    exact (hc' _).mpr (hstar g ((hc' g).mp hg))

end Langlands.Endoscopy.MW
