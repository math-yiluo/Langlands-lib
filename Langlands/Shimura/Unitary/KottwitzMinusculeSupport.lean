import Langlands.Shimura.Unitary.KottwitzGeometricDescent
import Langlands.Shimura.Unitary.KottwitzTraceWeights
import Langlands.Group.GL.UpperUnipotent
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # The exponents of the minuscule similitude double coset -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open NumberField IsDedekindDomain Langlands.Global.AdelicFunctoriality
open scoped Classical NumberField TensorProduct Matrix

universe u v w uU uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual LevelHecke

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- The extension of a free cocharacter coordinate to a labelled CM factor. -/
def labelledExponent (a : Cocharacter E n) (i : K →+* ℂ) (k : Fin n) : ℤ :=
  cocharExtend a ((cmFactorEmbeddingEquiv Φ hΦ).symm i) k

theorem labelledExponent_conj (a : Cocharacter E n) (i : K →+* ℂ) (k : Fin n) :
    labelledExponent hΦ a (ComplexEmbedding.conjugate i) k =
      a.1 - labelledExponent hΦ a i k.rev := by
  rw [labelledExponent, cmFactorEmbeddingEquiv_symm_conjugate, cocharExtend_cmSwap, labelledExponent]

/-- The positions with valuation exponent one in the indicated CM factor. -/
def exponentPositions (a : Cocharacter E n) (i : K →+* ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun k => labelledExponent hΦ a i k = 1

/-- The positions with valuation exponent one for the original Hodge point. -/
def hodgePositions (nfun : (K →+* ℂ) → ℕ) (i : K →+* ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n => k.val < nfun i

@[simp] theorem mem_exponentPositions (a : Cocharacter E n) (i : K →+* ℂ) (k : Fin n) :
    k ∈ exponentPositions hΦ a i ↔ labelledExponent hΦ a i k = 1 := by
  simp [exponentPositions]

@[simp] theorem mem_hodgePositions (nfun : (K →+* ℂ) → ℕ) (i : K →+* ℂ) (k : Fin n) :
    k ∈ hodgePositions (n := n) nfun i ↔ k.val < nfun i := by
  simp [hodgePositions]

private theorem hodgePositions_card (nfun : (K →+* ℂ) → ℕ)
    (i : K →+* ℂ) (h : nfun i ≤ n) : (hodgePositions (n := n) nfun i).card = nfun i := by
  have he : hodgePositions (n := n) nfun i = Finset.univ.map (Fin.castLEEmb h) := by
    ext k
    simp only [mem_hodgePositions, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun hk => ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.isLt⟩
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The binary exponents with the Hodge multiplicities in every CM factor. -/
def IsMinusculeExponent (nfun : (K →+* ℂ) → ℕ) (a : Cocharacter E n) : Prop :=
  a.1 = 1 ∧ (∀ i k, labelledExponent hΦ a i k = 0 ∨ labelledExponent hΦ a i k = 1) ∧
    ∀ i, (exponentPositions hΦ a i).card = nfun i

theorem exponentPositions_conj {nfun : (K →+* ℂ) → ℕ} {a : Cocharacter E n}
    (ha : IsMinusculeExponent hΦ nfun a) (i : K →+* ℂ) (k : Fin n) :
    k ∈ exponentPositions hΦ a (ComplexEmbedding.conjugate i) ↔
      k.rev ∉ exponentPositions hΦ a i := by
  simp only [mem_exponentPositions, labelledExponent_conj, ha.1]
  rcases ha.2.1 i k.rev with h | h <;> simp [h]

private theorem hodgePositions_conj {nfun : (K →+* ℂ) → ℕ}
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    (i : K →+* ℂ) (k : Fin n) :
    k ∈ hodgePositions nfun (ComplexEmbedding.conjugate i) ↔ k.rev ∉ hodgePositions nfun i := by
  simp only [mem_hodgePositions, Fin.val_rev]
  have := hconj i
  have := k.isLt
  omega

theorem labelledExponent_frobenius_iff (r : ℕ) (a : Cocharacter E n) :
    cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a ↔
      ∀ i k, labelledExponent hΦ a ((frobeniusPerm K p θ ^ r) i) k = labelledExponent hΦ a i k := by
  constructor
  · intro h i k
    let e := cmFactorEmbeddingEquiv Φ hΦ
    have he := cocharExtend_apply_of_cocharPullback_eq h (e.symm i) k
    rw [frobeniusCMPerm, ofEmbeddingPerm_pow_apply, Equiv.apply_symm_apply] at he
    exact he
  · intro h
    refine Prod.ext ?_ ?_
    · rfl
    funext τ k
    let e := cmFactorEmbeddingEquiv Φ hΦ
    have he := h (e (τ, true)) k
    unfold labelledExponent at he
    rw [Equiv.symm_apply_apply, ← ofEmbeddingPerm_pow_apply] at he
    change cocharExtend a (((frobeniusCMPerm hΦ θ ^ r : CMPerm _) : Equiv.Perm _) (τ, true)) k = _ at he
    rw [CMPerm.apply_eq_base] at he
    dsimp only [cocharPullback_apply]
    by_cases hc : CMPerm.crosses (frobeniusCMPerm hΦ θ ^ r) τ = true
    · simpa only [hc, Bool.true_xor, cocharExtend, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using he
    · have hfalse := Bool.eq_false_iff.mpr hc
      simpa only [hfalse, Bool.xor_false, cocharExtend, Bool.false_eq_true, ite_false, ite_true] using he

section MatrixCoordinates

variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

/-- The unit of the tensor algebra underlying the actual similitude point. -/
abbrev pointTensorUnit : σ.rationalInvolution.Points S →* (S ⊗[ℚ] A)ˣ :=
  (σ.rationalInvolution.baseChange S).underlyingUnit

/-- Matrix coordinates retain the known inverse of an actual point. -/
def pointMatrixUnit (i : K →+* ℂ) : σ.rationalInvolution.Points S →*
    (Matrix (Fin n) (Fin n) (PadicAlgCl p))ˣ :=
  (Units.map ((Pi.evalRingHom _ i).comp (C.coordinatesOver e)).toMonoidHom).comp pointTensorUnit

@[simp] theorem pointMatrixUnit_val (i : K →+* ℂ) (g : σ.rationalInvolution.Points S) :
    (pointMatrixUnit C e i g).val = pointMatrices C e g i := rfl

@[simp] theorem pointMatrices_one (i : K →+* ℂ) :
    pointMatrices C e (1 : σ.rationalInvolution.Points S) i = 1 := by
  rw [← pointMatrixUnit_val, map_one, Units.val_one]

@[simp] theorem pointMatrices_mul (g h : σ.rationalInvolution.Points S) (i : K →+* ℂ) :
    pointMatrices C e (g * h) i = pointMatrices C e g i * pointMatrices C e h i := by
  rw [← pointMatrixUnit_val, map_mul, Units.val_mul, pointMatrixUnit_val, pointMatrixUnit_val]

theorem pointMatrices_inv_mul (g : σ.rationalInvolution.Points S) (i : K →+* ℂ) :
    pointMatrices C e g⁻¹ i * pointMatrices C e g i = 1 := by
  rw [← pointMatrices_mul, inv_mul_cancel, pointMatrices_one]

theorem pointMatrices_mul_inv (g : σ.rationalInvolution.Points S) (i : K →+* ℂ) :
    pointMatrices C e g i * pointMatrices C e g⁻¹ i = 1 := by
  rw [← pointMatrices_mul, mul_inv_cancel, pointMatrices_one]

theorem pointMatrices_injective (hn : 0 < n) : Function.Injective (pointMatrices C e) := by
  have hs : Function.Injective (algebraMap S (S ⊗[ℚ] A)) := by
    intro x y he
    have i : K →+* ℂ := Classical.choice (show Nonempty (K →+* ℂ) from inferInstance)
    let a : Fin n := ⟨0, hn⟩
    apply e.injective
    have hm := congrArg (fun z => C.coordinatesOver e z i a a) he
    change e x = e y
    simpa only [GeometricChart.coordinatesOver_scalar, Matrix.diagonal_apply_eq] using hm
  intro g h hgh
  apply (σ.rationalInvolution.baseChange S).underlyingUnit_injective hs
  apply Units.ext
  exact C.coordinatesOver_injective e hgh

theorem mem_matrixOrder_iff (x : S ⊗[ℚ] A) :
    x ∈ matrixOrder C e ↔ ∀ i k l, C.coordinatesOver e x i k l ∈ geometricIntegers p := Iff.rfl

theorem mem_integralLevel_iff (g : σ.rationalInvolution.Points S) :
    g ∈ integralLevel C e ↔ (∀ i k l, pointMatrices C e g i k l ∈ geometricIntegers p) ∧
      ∀ i k l, pointMatrices C e g⁻¹ i k l ∈ geometricIntegers p := Iff.rfl

theorem matrixOrder_involution (hn : 0 < n) {x : S ⊗[ℚ] A} (hx : x ∈ matrixOrder C e) :
    σ.rationalInvolution.baseChange S x ∈ matrixOrder C e := by
  rw [mem_matrixOrder_iff] at hx ⊢
  intro i k l
  rw [C.coordinatesOver_involution e hn]
  exact hx _ _ _

private theorem det_mem_geometricIntegers {M : Matrix (Fin n) (Fin n) (PadicAlgCl p)}
    (h : ∀ k l, M k l ∈ geometricIntegers p) : M.det ∈ geometricIntegers p := by
  let N : Matrix (Fin n) (Fin n) (geometricIntegers p) := fun k l => ⟨M k l, h k l⟩
  have he : N.map (geometricIntegers p).subtype = M := rfl
  have hd := RingHom.map_det (geometricIntegers p).subtype N
  rw [RingHom.mapMatrix_apply] at hd
  rw [← he, ← hd]
  exact N.det.property

private theorem norm_eq_one_of_mul_eq_one {x y : PadicAlgCl p}
    (hx : x ∈ geometricIntegers p) (hy : y ∈ geometricIntegers p) (hxy : x * y = 1) : ‖x‖ = 1 := by
  have h := congrArg norm hxy
  rw [norm_mul, norm_one] at h
  have hx' := (mem_geometricIntegers_iff_norm_le_one x).mp hx
  have hy' := (mem_geometricIntegers_iff_norm_le_one y).mp hy
  have := mul_le_mul_of_nonneg_left hy' (norm_nonneg x)
  rw [h, mul_one] at this
  exact hx'.antisymm this

private theorem norm_multiplier_integralLevel (hn : 0 < n) {g : σ.rationalInvolution.Points S}
    (hg : g ∈ integralLevel C e) : ‖e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S)‖ = 1 := by
  let μ := AlgebraInvolution.Points.multiplier σ.rationalInvolution S
  have hmem {g : σ.rationalInvolution.Points S} (hg : g ∈ integralLevel C e) :
      e (μ g : S) ∈ geometricIntegers p := by
    have hx : (pointTensorUnit g).val ∈ matrixOrder C e := hg.1
    have hprod := mul_mem hx (matrixOrder_involution C e hn hx)
    have heq := ((σ.rationalInvolution.baseChange S).mem_similitudes_iff g.1).mp g.2
    rw [show (pointTensorUnit g).val = (g.1.1 : S ⊗[ℚ] A) from rfl, heq] at hprod
    have i : K →+* ℂ := Classical.choice (show Nonempty (K →+* ℂ) from inferInstance)
    let a : Fin n := ⟨0, hn⟩
    have he := (mem_matrixOrder_iff C e _).mp hprod i a a
    simp only [GeometricChart.coordinatesOver_scalar, Matrix.diagonal_apply_eq] at he
    exact he
  refine norm_eq_one_of_mul_eq_one (hmem hg) (hmem (inv_mem hg) : e (μ g⁻¹ : S) ∈ _) ?_
  rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]

private theorem norm_det_integralLevel {g : σ.rationalInvolution.Points S}
    (hg : g ∈ integralLevel C e) (i : K →+* ℂ) : ‖(pointMatrices C e g i).det‖ = 1 := by
  have h₁ : ∀ k l, pointMatrices C e g i k l ∈ geometricIntegers p :=
    ((mem_integralLevel_iff C e g).mp hg).1 i
  have h₂ : ∀ k l, pointMatrices C e g⁻¹ i k l ∈ geometricIntegers p :=
    ((mem_integralLevel_iff C e g).mp hg).2 i
  exact norm_eq_one_of_mul_eq_one (det_mem_geometricIntegers h₁)
    (det_mem_geometricIntegers h₂) (by rw [← Matrix.det_mul, pointMatrices_mul_inv, Matrix.det_one])

theorem cocharacterPoint_coordinates {a : Cocharacter E n} {t : σ.rationalInvolution.Points S}
    (ht : IsCocharacterPoint hΦ C e a t) (i : K →+* ℂ) :
    pointMatrices C e t i = Matrix.diagonal fun k => (p : PadicAlgCl p) ^ labelledExponent hΦ a i k := by
  simpa only [labelledExponent, Equiv.apply_symm_apply] using ht.2 ((cmFactorEmbeddingEquiv Φ hΦ).symm i)

theorem cocharacterPoint_inverse {a : Cocharacter E n} {t : σ.rationalInvolution.Points S}
    (ht : IsCocharacterPoint hΦ C e a t) (i : K →+* ℂ) :
    pointMatrices C e t⁻¹ i = Matrix.diagonal fun k => (p : PadicAlgCl p) ^ (-labelledExponent hΦ a i k) := by
  let u := Units.mk0 (p : PadicAlgCl p) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have he : pointMatrixUnit C e i t = diagUnit (fun k => u ^ labelledExponent hΦ a i k) := by
    apply Units.ext
    have h := ht.2 ((cmFactorEmbeddingEquiv Φ hΦ).symm i)
    rw [Equiv.apply_symm_apply] at h
    simpa only [pointMatrixUnit_val, diagUnit_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, u,
      labelledExponent] using h
  rw [← pointMatrixUnit_val, map_inv, he]
  change Matrix.diagonal (fun k => (((u ^ labelledExponent hΦ a i k)⁻¹ : (PadicAlgCl p)ˣ) : PadicAlgCl p)) = _
  simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, u, zpow_neg]

private theorem pointMatrices_upper_inverse {g : σ.rationalInvolution.Points S}
    (hg : IsUpperUnipotent C e g) (i : K →+* ℂ) :
    (pointMatrices C e g⁻¹ i).IsUpperTriangular ∧ ∀ k, pointMatrices C e g⁻¹ i k k = 1 := by
  have h : pointMatrixUnit C e i g ∈ GeneralLinear.upperUnipotent n (PadicAlgCl p) :=
    ⟨fun _ _ hkl => hg.2.2 i _ _ hkl, hg.2.1 i⟩
  rw [← pointMatrixUnit_val, map_inv]
  exact inv_mem h

end MatrixCoordinates

section TestFunction

variable [Module.Finite ℚ A] {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

private local instance (X : PadicField.{uU} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

local notation "S" => D.extension.field.Carrier
local notation "e" => D.extension.embedding.restrictScalars ℚ
local notation "C" => D.geometric
local notation "G" => D.ExtensionPoints
local notation "J" => D.extensionSubgroup
local notation "R" => S ⊗[ℚ] A

private theorem phi_apply (q : G ⧸ J) :
    D.phi.val q = if q ∈ MulAction.orbit J (D.representative : G ⧸ J) then 1 else 0 := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  exact heckeElement_apply ℚ D.extensionLevel D.extensionLevel D.representative q

theorem phi_apply_of_mem_support {q : G ⧸ J} (hq : q ∈ D.phi.val.support) : D.phi.val q = 1 := by
  have h := Finsupp.mem_support_iff.mp hq
  rw [phi_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem phi_mem_support_iff {q : G ⧸ J} :
    q ∈ D.phi.val.support ↔ ∃ k : J, q = ((k : G) * D.representative : G) := by
  rw [Finsupp.mem_support_iff, phi_apply]
  constructor
  · intro h
    split_ifs at h with hq
    · obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hq
      exact ⟨k, hk.symm⟩
    · exact absurd rfl h
  · rintro ⟨k, rfl⟩
    have hmem : (((k : G) * D.representative : G) : G ⧸ J) ∈
        MulAction.orbit J (D.representative : G ⧸ J) := ⟨k, rfl⟩
    simp only [hmem, ↓reduceIte]
    exact one_ne_zero

theorem factor_of_phi_mem_support {g : G} (hg : (g : G ⧸ J) ∈ D.phi.val.support) :
    ∃ k l : J, g = (k : G) * D.representative * l := by
  obtain ⟨k, hk⟩ := (phi_mem_support_iff D).mp hg
  let l : J := ⟨((k : G) * D.representative)⁻¹ * g, QuotientGroup.eq.mp hk.symm⟩
  refine ⟨k, l, ?_⟩
  change g = _ * (_⁻¹ * g)
  group

theorem prime_norm_pos_lt_one : 0 < ‖(p : PadicAlgCl p)‖ ∧ ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.spectralNorm_eq, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
    spectralNorm_extends, Padic.norm_p]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact ⟨inv_pos.mpr (zero_lt_one.trans hp), inv_lt_one_of_one_lt₀ hp⟩

theorem geomPrime_zpow_mem_iff (z : ℤ) : (p : PadicAlgCl p) ^ z ∈ geometricIntegers p ↔ 0 ≤ z := by
  rw [mem_geometricIntegers_iff_norm_le_one, norm_zpow,
    zpow_le_one_iff_right_of_lt_one₀ prime_norm_pos_lt_one.1 prime_norm_pos_lt_one.2]

private theorem same_prime_zpow_of_norm_eq {a b : ℤ}
    (h : ‖(p : PadicAlgCl p) ^ a‖ = ‖(p : PadicAlgCl p) ^ b‖) : a = b := by
  simp only [norm_zpow] at h
  exact zpow_right_injective₀ prime_norm_pos_lt_one.1 prime_norm_pos_lt_one.2.ne h

private theorem inverse_diagonal_point {g : G} (i : K →+* ℂ) (d : Fin n → (PadicAlgCl p)ˣ)
    (h : pointMatrices C e g i = Matrix.diagonal fun k => (d k : PadicAlgCl p)) :
    pointMatrices C e g⁻¹ i = Matrix.diagonal fun k => ((d k)⁻¹ : (PadicAlgCl p)ˣ).val := by
  have he : pointMatrixUnit C e i g = diagUnit d := Units.ext h
  rw [← pointMatrixUnit_val, map_inv, he]
  rfl

private theorem representative_orders :
    (pointTensorUnit D.representative).val ∈ matrixOrder C e ∧
      (p : S) • (pointTensorUnit D.representative⁻¹).val ∈ matrixOrder C e := by
  let pUnit := Units.mk0 (p : PadicAlgCl p) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let d (i : K →+* ℂ) (k : Fin n) : (PadicAlgCl p)ˣ := if k.val < nfun i then pUnit else 1
  have h (i : K →+* ℂ) : pointMatrices C e D.representative i =
      Matrix.diagonal fun k => (d i k : PadicAlgCl p) := by
    rw [D.representative_spec.2 i]
    congr 1
    funext k
    by_cases hk : k.val < nfun i <;> simp [d, hk, pUnit]
  have hscalar (x : R) (i : K →+* ℂ) (k l : Fin n) :
      GeometricChart.coordinatesOver C e ((p : S) • x) i k l = (p : PadicAlgCl p) * GeometricChart.coordinatesOver C e x i k l := by
    rw [Algebra.smul_def, map_mul, Pi.mul_apply, GeometricChart.coordinatesOver_scalar, Matrix.diagonal_mul, map_natCast]
  constructor
  · rw [mem_matrixOrder_iff]
    intro i k l
    change pointMatrices C e D.representative i k l ∈ geometricIntegers p
    rw [h]
    by_cases hkl : k = l
    · subst l
      by_cases hk : k.val < nfun i
      · simp [d, hk, pUnit]
      · simp [d, hk]
    · simp [Matrix.diagonal_apply_ne _ hkl, zero_mem]
  · rw [mem_matrixOrder_iff]
    intro i k l
    rw [hscalar]
    change (p : PadicAlgCl p) * pointMatrices C e D.representative⁻¹ i k l ∈ geometricIntegers p
    rw [inverse_diagonal_point D i (d i) (h i)]
    by_cases hkl : k = l
    · subst l
      by_cases hk : k.val < nfun i
      · have hp : (p : PadicAlgCl p) ≠ 0 := pUnit.ne_zero
        simp [d, hk, pUnit, mul_inv_cancel₀ hp, one_mem]
      · simp [d, hk]
    · simp [Matrix.diagonal_apply_ne _ hkl, zero_mem]

/-- The two integral lattice bounds for all points of the minuscule double coset. -/
theorem phi_orders {g : G} (hg : (g : G ⧸ J) ∈ D.phi.val.support) :
    (pointTensorUnit g).val ∈ matrixOrder C e ∧
      (p : S) • (pointTensorUnit g⁻¹).val ∈ matrixOrder C e := by
  obtain ⟨k, l, rfl⟩ := factor_of_phi_mem_support D hg
  obtain ⟨h, hi⟩ := representative_orders D
  constructor
  · simp only [map_mul, Units.val_mul]
    exact mul_mem (mul_mem k.property.1 h) l.property.1
  · simp only [mul_inv_rev, map_mul, Units.val_mul]
    rw [← mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem l.property.2 (mul_mem hi k.property.2)

private theorem det_binary_diagonal (a : Fin n → ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    (Matrix.diagonal (fun i => (p : PadicAlgCl p) ^ a i)).det =
      (p : PadicAlgCl p) ^ (Finset.univ.filter fun i => a i = 1).card := by
  rw [Matrix.det_diagonal, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases ha i with hi | hi <;> simp [hi]

/-- The Iwasawa exponent of every coset in the support of the test function is
binary with the Hodge multiplicities and is fixed by the extension Frobenius. -/
theorem phi_support_exponent (B : SphericalBaseChange hΦ D) (hn : 0 < n)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    {q : G ⧸ J} (hq : q ∈ D.phi.val.support) :
    let a := B.extensionIwasawa.exponent q
    IsMinusculeExponent hΦ nfun a ∧
      cocharPullback n (frobeniusCMPerm hΦ θ ^ (localDegree p θ nfun * j)) a = a := by
  intro a
  obtain ⟨t, u, ht, hu, he⟩ := (B.extensionIwasawa.exponent_spec q a).mp rfl
  let g : G := t * u
  have hg : (g : G ⧸ J) ∈ D.phi.val.support := by
    rw [he] at hq
    exact hq
  have htM (i : K →+* ℂ) : pointMatrices C e t i =
      Matrix.diagonal fun k => (p : PadicAlgCl p) ^ labelledExponent hΦ a i k := by
    simpa only [Equiv.apply_symm_apply, labelledExponent] using
      ht.2 ((cmFactorEmbeddingEquiv Φ hΦ).symm i)
  have hinv := cocharacterPoint_inverse hΦ C e ht
  obtain ⟨hx, hxi⟩ := phi_orders D hg
  have hb (i : K →+* ℂ) (k : Fin n) : labelledExponent hΦ a i k = 0 ∨ labelledExponent hΦ a i k = 1 := by
    have hl := (mem_matrixOrder_iff C e _).mp hx i k k
    change pointMatrices C e (t * u) i k k ∈ geometricIntegers p at hl
    rw [pointMatrices_mul, htM, Matrix.diagonal_mul, hu.2.1, mul_one] at hl
    have hh := (mem_matrixOrder_iff C e _).mp hxi i k k
    rw [Algebra.smul_def, map_mul, Pi.mul_apply, GeometricChart.coordinatesOver_scalar,
      Matrix.diagonal_mul, map_natCast] at hh
    change (p : PadicAlgCl p) * pointMatrices C e (t * u)⁻¹ i k k ∈ geometricIntegers p at hh
    rw [mul_inv_rev, pointMatrices_mul, hinv, Matrix.mul_diagonal,
      (pointMatrices_upper_inverse C e hu i).2, one_mul, ← zpow_one_add₀
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)] at hh
    have hlo := (geomPrime_zpow_mem_iff _).1 hl
    have hhi := (geomPrime_zpow_mem_iff _).1 hh
    omega
  obtain ⟨k, l, hl⟩ := factor_of_phi_mem_support D hg
  have hμ : ‖e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S)‖ =
      ‖(p : PadicAlgCl p)‖ := by
    simp only [hl, map_mul, Units.val_mul, norm_mul, norm_multiplier_integralLevel C e hn k.property,
      norm_multiplier_integralLevel C e hn l.property, D.representative_spec.1, one_mul, mul_one]
  have hμt : e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S) =
      (p : PadicAlgCl p) ^ a.1 := by
    simp only [g, map_mul, hu.1, mul_one, ht.1]
  have ha₀ : a.1 = 1 := by
    have hnorm : ‖(p : PadicAlgCl p) ^ a.1‖ = ‖(p : PadicAlgCl p) ^ (1 : ℤ)‖ := by
      rw [← hμt, zpow_one]
      exact hμ
    exact same_prime_zpow_of_norm_eq hnorm
  have hcard (i : K →+* ℂ) : (exponentPositions hΦ a i).card = nfun i := by
    have hdet : ‖(pointMatrices C e g i).det‖ = ‖(pointMatrices C e D.representative i).det‖ := by
      simp only [hl, pointMatrices_mul, Matrix.det_mul, norm_mul, norm_det_integralLevel C e k.property,
        norm_det_integralLevel C e l.property, one_mul, mul_one]
    have hrep : (pointMatrices C e D.representative i).det = (p : PadicAlgCl p) ^ nfun i := by
      calc
        _ = (p : PadicAlgCl p) ^ (hodgePositions (n := n) nfun i).card := by
          rw [D.representative_spec.2, Matrix.det_diagonal, ← Finset.prod_const, hodgePositions, Finset.prod_filter]
          exact Finset.prod_congr rfl fun k _ => by by_cases hk : k.val < nfun i <;> simp [hk]
        _ = _ := by rw [hodgePositions_card nfun i (by have := hconj i; omega)]
    have huDet : (pointMatrices C e u i).det = 1 := by
      have hut : (pointMatrices C e u i).IsUpperTriangular := fun _ _ hkl => hu.2.2 i _ _ hkl
      rw [Matrix.det_of_isUpperTriangular hut]
      simp only [hu.2.1, Finset.prod_const_one]
    change ‖(pointMatrices C e (t * u) i).det‖ = _ at hdet
    rw [pointMatrices_mul, Matrix.det_mul, huDet, mul_one, htM, det_binary_diagonal _ (hb i), hrep,
      ← zpow_natCast, ← zpow_natCast] at hdet
    exact_mod_cast same_prime_zpow_of_norm_eq hdet
  refine ⟨⟨ha₀, hb, hcard⟩, (labelledExponent_frobenius_iff hΦ _ _).mpr ?_⟩
  intro i k
  have heq := GeometricChart.coordinatesOver_frobenius C hn D.extension (pointTensorUnit t).val i k k
  change pointMatrices C e t _ k k = (geometricFrobenius p ^ _) (pointMatrices C e t i k k) at heq
  simp only [htM, Matrix.diagonal_apply_eq, map_zpow₀, map_natCast] at heq
  exact same_prime_zpow_of_norm_eq (congrArg norm heq)

/-- The Iwasawa exponent datum forces positive matrix size. -/
theorem positive_size_of_sphericalBaseChange (B : SphericalBaseChange hΦ D) : 0 < n := by
  by_contra hn
  have hfin (k : Fin n) : False := by
    have := k.isLt
    omega
  have all_mem (g : G) : g ∈ J := (mem_integralLevel_iff C e g).mpr
    ⟨fun _ k _ => (hfin k).elim, fun _ k _ => (hfin k).elim⟩
  let q : G ⧸ J := ((1 : G) : G ⧸ J)
  have hq : q = (D.representative : G ⧸ J) := QuotientGroup.eq.mpr (by simpa using all_mem D.representative)
  have hu : IsUpperUnipotent C e (1 : G) :=
    ⟨map_one _, fun _ k => (hfin k).elim, fun _ k => (hfin k).elim⟩
  have h₀ := (B.extensionIwasawa.exponent_spec q (0 : Cocharacter E n)).mpr
    ⟨1, 1, ⟨by simp, fun _ => Matrix.ext fun k _ => (hfin k).elim⟩, hu, by simp [q]⟩
  have h₁ := (B.extensionIwasawa.exponent_spec q (1, 0)).mpr
    ⟨D.representative, 1, ⟨by simpa using D.representative_spec.1,
      fun _ => Matrix.ext fun k _ => (hfin k).elim⟩, hu, by simpa using hq⟩
  exact zero_ne_one (congrArg Prod.fst (h₀.symm.trans h₁))

end TestFunction

section WeylMatching

private def matchOrder (s t : Finset (Fin n)) (h : s.card = t.card) : s ≃o t :=
  (s.orderIsoOfFin rfl).symm.trans (t.orderIsoOfFin h.symm)

private def matchPermutation (s t : Finset (Fin n)) (h : s.card = t.card) : Equiv.Perm (Fin n) :=
  Equiv.subtypeCongr (matchOrder s t h).toEquiv
    ((Equiv.subtypeEquivRight fun k => (Finset.mem_compl (s := s) (a := k)).symm).trans
      ((matchOrder sᶜ tᶜ (by rw [Finset.card_compl, Finset.card_compl, h])).toEquiv.trans
        (Equiv.subtypeEquivRight fun k => Finset.mem_compl (s := t) (a := k))))

private def Matches (s t : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, π i ∈ t ↔ i ∈ s) ∧ StrictMonoOn π (s : Set (Fin n)) ∧ StrictMonoOn π (sᶜ : Finset (Fin n))

private theorem matchPermutation_matches (s t : Finset (Fin n)) (h : s.card = t.card) :
    Matches s t (matchPermutation s t h) := by
  let e := matchOrder s t h
  let e' := matchOrder sᶜ tᶜ (by rw [Finset.card_compl, Finset.card_compl, h])
  have hs (i : Fin n) (hi : i ∈ s) : matchPermutation s t h i = e ⟨i, hi⟩ := by
    simp only [matchPermutation, Equiv.subtypeCongr, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl,
      e]
    rfl
  have ht (i : Fin n) (hi : i ∉ s) : matchPermutation s t h i = e' ⟨i, Finset.mem_compl.mpr hi⟩ := by
    simp only [matchPermutation, Equiv.subtypeCongr, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr,
      Equiv.subtypeEquivRight_apply, e']
    rfl
  refine ⟨fun i => ?_, fun i hi k hk hik => ?_, fun i hi k hk hik => ?_⟩
  · by_cases hi : i ∈ s
    · simp [hs i hi, hi]
    · have hnot := Finset.mem_compl.mp (e' ⟨i, Finset.mem_compl.mpr hi⟩).property
      simp [ht i hi, hi, hnot]
  · rw [hs i hi, hs k hk]
    exact e.strictMono hik
  · rw [ht i (Finset.mem_compl.mp hi), ht k (Finset.mem_compl.mp hk)]
    exact e'.strictMono hik

private theorem matches_agree_on {s t : Finset (Fin n)} (h : s.card = t.card)
    {f g : Fin n → Fin n} (hf : ∀ i ∈ s, f i ∈ t) (hg : ∀ i ∈ s, g i ∈ t)
    (hf' : StrictMonoOn f s) (hg' : StrictMonoOn g s) {x : Fin n} (hx : x ∈ s) : f x = g x := by
  let e := s.orderEmbOfFin (rfl : s.card = s.card)
  have h₁ : f ∘ e = t.orderEmbOfFin h.symm := Finset.orderEmbOfFin_unique h.symm
    (fun i => hf _ (Finset.orderEmbOfFin_mem _ _ i))
    (fun i j hij => hf' (Finset.orderEmbOfFin_mem _ _ i) (Finset.orderEmbOfFin_mem _ _ j)
      (e.strictMono hij))
  have h₂ : g ∘ e = t.orderEmbOfFin h.symm := Finset.orderEmbOfFin_unique h.symm
    (fun i => hg _ (Finset.orderEmbOfFin_mem _ _ i))
    (fun i j hij => hg' (Finset.orderEmbOfFin_mem _ _ i) (Finset.orderEmbOfFin_mem _ _ j)
      (e.strictMono hij))
  obtain ⟨i, rfl⟩ : x ∈ Set.range e := by simpa [e] using hx
  exact congrFun (h₁.trans h₂.symm) i

private theorem matches_unique {s t : Finset (Fin n)} (h : s.card = t.card)
    {π π' : Equiv.Perm (Fin n)} (hπ : Matches s t π) (hπ' : Matches s t π') : π = π' := by
  refine Equiv.ext fun i => ?_
  by_cases hi : i ∈ s
  · exact matches_agree_on h (fun k => (hπ.1 k).mpr) (fun k => (hπ'.1 k).mpr) hπ.2.1 hπ'.2.1 hi
  · exact matches_agree_on (by rw [Finset.card_compl, Finset.card_compl, h])
      (fun k hk => Finset.mem_compl.mpr (mt (hπ.1 k).mp (Finset.mem_compl.mp hk)))
      (fun k hk => Finset.mem_compl.mpr (mt (hπ'.1 k).mp (Finset.mem_compl.mp hk)))
      hπ.2.2 hπ'.2.2 (Finset.mem_compl.mpr hi)

private theorem hodge_frobenius_multiple (nfun : (K →+* ℂ) → ℕ) (j : ℕ) (i : K →+* ℂ) :
    nfun ((frobeniusPerm K p θ ^ (localDegree p θ nfun * j)) i) = nfun i := by
  rw [pow_mul]
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    exact hodgeOrbitDegree_preserves (frobeniusPerm K p θ) nfun i

variable [Module.Finite ℚ A] {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

private local instance (X : PadicField.{uU} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

local notation "S" => D.extension.field.Carrier
local notation "e" => D.extension.embedding.restrictScalars ℚ
local notation "C" => D.geometric
local notation "G" => D.ExtensionPoints
local notation "J" => D.extensionSubgroup
local notation "R" => S ⊗[ℚ] A

private theorem permMatrix_entry (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    (π.permMatrix (PadicAlgCl p)) a b = if π a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def]

private theorem permMatrix_diag_conjugate (π : Equiv.Perm (Fin n)) (d : Fin n → PadicAlgCl p) :
    π.permMatrix (PadicAlgCl p) * Matrix.diagonal d * (π⁻¹).permMatrix (PadicAlgCl p) =
      Matrix.diagonal (d ∘ π) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (π a)]
  · rw [Matrix.mul_diagonal, permMatrix_entry, ite_eq_left rfl, one_mul, permMatrix_entry]
    by_cases hab : a = b <;> simp [Equiv.Perm.inv_def, hab, mul_comm]
  · intro l _ hl
    rw [Matrix.mul_diagonal, permMatrix_entry, ite_eq_right (Ne.symm hl), zero_mul, zero_mul]
  · simp

/-- Every Frobenius-fixed minuscule exponent has a representative in the
original double coset, obtained by an integral unitary Weyl conjugation. -/
theorem exists_minusculePoint (hn : 0 < n) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    {a : Cocharacter E n} (ha : IsMinusculeExponent hΦ nfun a)
    (hF : cocharPullback n (frobeniusCMPerm hΦ θ ^ (localDegree p θ nfun * j)) a = a) :
    ∃ t : G, IsCocharacterPoint hΦ C e a t ∧ (t : G ⧸ J) ∈ D.phi.val.support := by
  let U := exponentPositions hΦ a
  let H := hodgePositions (n := n) nfun
  have hsize i : (U i).card = (H i).card := (ha.2.2 i).trans
    (hodgePositions_card nfun i (by have := hconj i; omega)).symm
  let π i := matchPermutation (U i) (H i) (hsize i)
  have hπ i : Matches (U i) (H i) (π i) := matchPermutation_matches _ _ _
  have hπconj i : π (ComplexEmbedding.conjugate i) = Fin.revPerm * π i * Fin.revPerm := by
    apply matches_unique (hsize _)
    · exact hπ _
    · have hU (k : Fin n) : k ∈ U (ComplexEmbedding.conjugate i) ↔ k.rev ∉ U i :=
        exponentPositions_conj hΦ ha i k
      have hH (k : Fin n) : k ∈ H (ComplexEmbedding.conjugate i) ↔ k.rev ∉ H i :=
        hodgePositions_conj hconj i k
      refine ⟨fun k => ?_, fun k hk l hl hkl => ?_, fun k hk l hl hkl => ?_⟩
      · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, hH, hU, Fin.rev_rev, (hπ i).1]
      · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
        exact (hπ i).2.2 (Finset.mem_compl.mpr ((hU l).mp hl))
          (Finset.mem_compl.mpr ((hU k).mp hk)) (Fin.rev_lt_rev.mpr hkl)
      · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
        apply (hπ i).2.1 _ _ (Fin.rev_lt_rev.mpr hkl)
        · exact not_not.mp (mt (hU l).mpr (Finset.mem_compl.mp hl))
        · exact not_not.mp (mt (hU k).mpr (Finset.mem_compl.mp hk))
  let r := localDegree p θ nfun * j
  have hπF (i : K →+* ℂ) : π ((frobeniusPerm K p θ ^ r) i) = π i := by
    have hU : U ((frobeniusPerm K p θ ^ r) i) = U i := by
      ext k
      simp only [U, mem_exponentPositions, (labelledExponent_frobenius_iff hΦ r a).mp hF i k]
    have hH : H ((frobeniusPerm K p θ ^ r) i) = H i := by
      ext k
      simp only [H, r, mem_hodgePositions, hodge_frobenius_multiple nfun j i]
    apply matches_unique (hsize i)
    · simpa only [hU, hH] using hπ ((frobeniusPerm K p θ ^ r) i)
    · exact hπ i
  let M i := (π i).permMatrix (PadicAlgCl p)
  let N i := ((π i)⁻¹).permMatrix (PadicAlgCl p)
  have hcoeff (π' : Equiv.Perm (Fin n)) (a b : Fin n) :
      π'.permMatrix (PadicAlgCl p) a b ∈ Set.range (algebraMap ℚ_[p] (PadicAlgCl p)) := by
    rw [permMatrix_entry]
    split_ifs
    · exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩
  obtain ⟨x, hx⟩ := GeometricChart.exists_coordinatesOver_eq C hn hunr D.extension M
    (fun i a b => hcoeff (π i) a b) (fun i => by
      have h := congrArg (fun π' : Equiv.Perm (Fin n) => π'.permMatrix (PadicAlgCl p)) (hπF i)
      exact h)
  obtain ⟨y, hy⟩ := GeometricChart.exists_coordinatesOver_eq C hn hunr D.extension N
    (fun i a b => hcoeff (π i)⁻¹ a b) (fun i => by
      have h := congrArg (fun π' : Equiv.Perm (Fin n) => (π'⁻¹).permMatrix (PadicAlgCl p)) (hπF i)
      exact h)
  have hxy : x * y = 1 := GeometricChart.coordinatesOver_injective C e (by
    rw [map_mul, hx, hy, map_one]
    funext i
    change (π i).permMatrix (PadicAlgCl p) * ((π i)⁻¹).permMatrix (PadicAlgCl p) = 1
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one])
  have hyx : y * x = 1 := GeometricChart.coordinatesOver_injective C e (by
    rw [map_mul, hx, hy, map_one]
    funext i
    change ((π i)⁻¹).permMatrix (PadicAlgCl p) * (π i).permMatrix (PadicAlgCl p) = 1
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one])
  have hstar : σ.rationalInvolution.baseChange S x = y := GeometricChart.coordinatesOver_injective C e (by
    funext i
    ext k l
    rw [GeometricChart.coordinatesOver_involution C e hn, hx, hy]
    simp only [M, N, permMatrix_entry, hπconj, Equiv.Perm.mul_apply, Fin.revPerm_apply,
      Fin.rev_rev, Fin.rev_inj, Equiv.Perm.inv_def, eq_comm]
    by_cases hkl : k = π i l
    · simp [hkl]
    · have hne : l ≠ (π i).symm k := fun h => hkl (by rw [h, Equiv.apply_symm_apply])
      simp only [hkl, hne, ↓reduceIte])
  let w : G := ⟨(⟨x, y, hxy, hyx⟩, 1), by
    rw [(σ.rationalInvolution.baseChange S).mem_similitudes_iff]
    change x * σ.rationalInvolution.baseChange S x = algebraMap S R (1 : S)
    rw [hstar, hxy, map_one]⟩
  have hxw : pointMatrices C e w = M := hx
  have hyw : pointMatrices C e w⁻¹ = N := hy
  have hint (π' : Equiv.Perm (Fin n)) (a b : Fin n) : π'.permMatrix (PadicAlgCl p) a b ∈ geometricIntegers p := by
    rw [permMatrix_entry]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hw : w ∈ J := (mem_integralLevel_iff C e w).mpr (by
    rw [hxw, hyw]
    exact ⟨fun i => hint (π i), fun i => hint (π i)⁻¹⟩)
  let t := w * D.representative * w⁻¹
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · have hμ : AlgebraInvolution.Points.multiplier σ.rationalInvolution S w = 1 := rfl
    simp only [t, map_mul, map_inv, hμ, inv_one, one_mul, mul_one, ha.1, zpow_one]
    exact D.representative_spec.1
  · intro τ
    let i := cmFactorEmbeddingEquiv Φ hΦ τ
    change pointMatrices C e t i = _
    rw [show t = w * D.representative * w⁻¹ from rfl, pointMatrices_mul, pointMatrices_mul, hxw, hyw, D.representative_spec.2]
    simp only [M, N]
    rw [permMatrix_diag_conjugate]
    congr 1
    funext k
    change (p : PadicAlgCl p) ^ (if (π i k).val < nfun i then 1 else 0 : ℕ) =
      (p : PadicAlgCl p) ^ cocharExtend a τ k
    have hmem : (π i k).val < nfun i ↔ cocharExtend a τ k = 1 := by
      have he := (hπ i).1 k
      simpa only [H, U, mem_hodgePositions, mem_exponentPositions, labelledExponent, i,
        Equiv.symm_apply_apply] using he
    simp only [hmem]
    have hk := ha.2.1 i k
    simp only [labelledExponent, i, Equiv.symm_apply_apply] at hk
    rcases hk with h | h <;> simp [h]
  · apply (phi_mem_support_iff D).mpr
    refine ⟨⟨w, hw⟩, QuotientGroup.eq.mpr ?_⟩
    change t⁻¹ * (w * D.representative) ∈ J
    rw [show t⁻¹ * (w * D.representative) = w by dsimp only [t]; group]
    exact hw

end WeylMatching

/-- The extension of the inverse torus weights to all CM labels has precisely
the multiplicities of a minuscule Iwasawa exponent. -/
theorem exists_frameBasisWeight_iff_isMinuscule {nfun : (K →+* ℂ) → ℕ}
    (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n) (a : Cocharacter E n) :
    (∃ T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees (cmHodge hΦ nfun) τ), frameBasisWeight T = a) ↔
      IsMinusculeExponent hΦ nfun a := by
  rw [exists_frameBasisWeight_iff (cmHodge hΦ nfun) (cmHodge_add hΦ nfun hconj)]
  let ε := cmFactorEmbeddingEquiv Φ hΦ
  have ht (τ : E →+* ℝ) (k : Fin n) : labelledExponent hΦ a (ε (τ, true)) k = a.2 τ k := by
    have h := congrArg (fun x => cocharExtend a x k) (ε.symm_apply_apply (τ, true))
    exact h
  have hf (τ : E →+* ℝ) (k : Fin n) : labelledExponent hΦ a (ε (τ, false)) k = a.1 - a.2 τ k.rev := by
    have h := congrArg (fun x => cocharExtend a x k) (ε.symm_apply_apply (τ, false))
    exact h
  have hcard (τ : E →+* ℝ) :
      exponentPositions hΦ a (ε (τ, true)) = Finset.univ.filter fun k => a.2 τ k = 1 := by
    ext k
    simp [ht]
  constructor
  · rintro ⟨h₀, hb, hc⟩
    refine ⟨h₀, ?_, ?_⟩
    · intro i k
      obtain ⟨⟨τ, b⟩, rfl⟩ := ε.surjective i
      cases b
      · rw [hf, h₀]
        rcases hb τ k.rev with h | h <;> simp [h]
      · rw [ht]
        exact hb τ k
    · intro i
      obtain ⟨⟨τ, b⟩, rfl⟩ := ε.surjective i
      cases b
      · have he : exponentPositions hΦ a (ε (τ, false)) =
            (exponentPositions hΦ a (ε (τ, true)))ᶜ.map Fin.revPerm.toEmbedding := by
          ext k
          rw [mem_exponentPositions, hf, h₀, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply,
            Finset.mem_compl, mem_exponentPositions, ht]
          rcases hb τ k.rev with h | h <;> simp [h]
        rw [he, Finset.card_map, Finset.card_compl, Fintype.card_fin, hcard, hc]
        have hsum := cmHodge_add hΦ nfun hconj τ
        change nfun (ε (τ, true)) + nfun (ε (τ, false)) = n at hsum
        change n - nfun (ε (τ, true)) = nfun (ε (τ, false))
        omega
      · rw [hcard]
        exact hc τ
  · intro hm
    exact ⟨hm.1, fun τ k => ht τ k ▸ hm.2.1 (ε (τ, true)) k, fun τ =>
      hcard τ ▸ hm.2.2 (ε (τ, true))⟩

end Langlands.Shimura.KottwitzLocal
