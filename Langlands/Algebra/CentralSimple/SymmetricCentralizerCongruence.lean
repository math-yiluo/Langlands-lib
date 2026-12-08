import Langlands.Algebra.CentralSimple.LandherrSquareRoot
import Langlands.GroupScheme.Quaternionic.Involution
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Local congruence classes of symmetric elements in a centralizer -/

noncomputable section

open scoped TensorProduct

namespace Langlands.CentralSimple

open Langlands.GroupScheme.Quaternionic

universe u v w

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B]
  (τ : FirstKindInvolution F B) (γ : B)

/-- The `F`-subspace of the `τ`-symmetric elements of `B` commuting with `γ`. -/
def symmetricCentralizer : Submodule F B :=
  LinearMap.ker ((τ.toLinearMap - LinearMap.id).prod
    (LinearMap.mulRight F γ - LinearMap.mulLeft F γ))

theorem mem_symmetricCentralizer {x : B} :
    x ∈ symmetricCentralizer τ γ ↔ τ x = x ∧ x * γ = γ * x := by
  change ((τ.toLinearMap - LinearMap.id : B →ₗ[F] B) x,
    (LinearMap.mulRight F γ - LinearMap.mulLeft F γ : B →ₗ[F] B) x) = 0 ↔ _
  rw [Prod.mk_eq_zero, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, sub_eq_zero]
  rfl

variable {J : Type w} [Fintype J] (e : Module.Basis J F (symmetricCentralizer τ γ))

/-- The coordinate map `c ↦ ∑ⱼ cⱼ (1 ⊗ eⱼ)` from `R^J` to `R ⊗[F] B`, for a basis `e` of the
symmetric centralizer. -/
def symmetricCentralizerCoord (R : Type*) [CommRing R] [Algebra F R] :
    (J → R) →ₗ[R] R ⊗[F] B :=
  Fintype.linearCombination R fun j => (1 : R) ⊗ₜ[F] ((e j : symmetricCentralizer τ γ) : B)

variable (R : Type*) [CommRing R] [Algebra F R]

theorem symmetricCentralizerCoord_algebraMap (c : J → F) :
    symmetricCentralizerCoord τ γ e R (fun j => algebraMap F R (c j)) =
      (1 : R) ⊗ₜ[F] (∑ j, c j • ((e j : symmetricCentralizer τ γ) : B)) := by
  simp only [symmetricCentralizerCoord, Fintype.linearCombination_apply, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul, algebraMap_smul]

theorem symmetricCentralizerCoord_baseChange (c : J → R) :
    τ.baseChange R (symmetricCentralizerCoord τ γ e R c) = symmetricCentralizerCoord τ γ e R c := by
  simp only [symmetricCentralizerCoord, Fintype.linearCombination_apply,
    FirstKindInvolution.map_sum, FirstKindInvolution.map_smul,
    FirstKindInvolution.baseChange_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [((mem_symmetricCentralizer τ γ).mp (e j).2).1]

theorem symmetricCentralizerCoord_mul_comm (c : J → R) :
    symmetricCentralizerCoord τ γ e R c * ((1 : R) ⊗ₜ[F] γ) =
      ((1 : R) ⊗ₜ[F] γ) * symmetricCentralizerCoord τ γ e R c := by
  simp only [symmetricCentralizerCoord, Fintype.linearCombination_apply, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [((mem_symmetricCentralizer τ γ).mp (e j).2).2]

/-- **Symmetric elements of a centralizer after extension of scalars.** Over a commutative
`F`-algebra `R`, every `τ`-symmetric element of `R ⊗[F] B` commuting with `1 ⊗ γ` lies in the
`R`-span of `1 ⊗ (symmetric centralizer of γ)`. -/
theorem exists_symmetricCentralizerCoord_eq (x : R ⊗[F] B) (hx : τ.baseChange R x = x)
    (hxg : x * ((1 : R) ⊗ₜ[F] γ) = ((1 : R) ⊗ₜ[F] γ) * x) :
    ∃ c : J → R, symmetricCentralizerCoord τ γ e R c = x := by
  classical
  let ψ₁ : B →ₗ[F] B := τ.toLinearMap - LinearMap.id
  let ψ₂ : B →ₗ[F] B := LinearMap.mulRight F γ - LinearMap.mulLeft F γ
  have h₁ : ∀ y : R ⊗[F] B,
      TensorProduct.AlgebraTensorModule.lTensor R R ψ₁ y = τ.baseChange R y - y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.AlgebraTensorModule.lTensor_tmul, FirstKindInvolution.baseChange_tmul,
        ← TensorProduct.tmul_sub]
      rfl
    | add y z hy hz => rw [map_add, hy, hz, (τ.baseChange R).map_add]; abel
  have h₂ : ∀ y : R ⊗[F] B,
      TensorProduct.AlgebraTensorModule.lTensor R R ψ₂ y =
        y * ((1 : R) ⊗ₜ[F] γ) - ((1 : R) ⊗ₜ[F] γ) * y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.AlgebraTensorModule.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.tmul_sub]
      rfl
    | add y z hy hz => rw [map_add, hy, hz, add_mul, mul_add]; abel
  have hpr : ∀ y : R ⊗[F] B, TensorProduct.prodRight F R R B B
      (TensorProduct.AlgebraTensorModule.lTensor R R (ψ₁.prod ψ₂) y) =
      (TensorProduct.AlgebraTensorModule.lTensor R R ψ₁ y,
        TensorProduct.AlgebraTensorModule.lTensor R R ψ₂ y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add y z hy hz => simp only [map_add, hy, hz, Prod.mk_add_mk]
  have hker : x ∈ LinearMap.ker
      (TensorProduct.AlgebraTensorModule.lTensor R R (ψ₁.prod ψ₂)) := by
    rw [LinearMap.mem_ker]
    apply (TensorProduct.prodRight F R R B B).injective
    rw [map_zero, hpr, h₁, h₂, hx, hxg, sub_self, sub_self]
    rfl
  rw [Module.Flat.ker_lTensor_eq R R (ψ₁.prod ψ₂)] at hker
  change x ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor R R
    (symmetricCentralizer τ γ).subtype) at hker
  obtain ⟨w, rfl⟩ := hker
  clear hx hxg
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    refine ⟨fun j => algebraMap F R (e.repr v j) * a, ?_⟩
    have hv : (v : B) = ∑ j, e.repr v j • ((e j : symmetricCentralizer τ γ) : B) := by
      have := congrArg Subtype.val (e.sum_repr v)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul] using this.symm
    rw [TensorProduct.AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply, hv,
      TensorProduct.tmul_sum, symmetricCentralizerCoord, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      Algebra.smul_def]
  | add w₁ w₂ hw₁ hw₂ =>
    obtain ⟨c₁, hc₁⟩ := hw₁
    obtain ⟨c₂, hc₂⟩ := hw₂
    exact ⟨c₁ + c₂, by rw [map_add, map_add, hc₁, hc₂]⟩

/-- **Local congruence classes are open.** Let `k` be a complete nontrivially normed field
over `F` with `2 ≠ 0`, `B` finite-dimensional, and `m` a `τ`-symmetric unit of `k ⊗[F] B`
commuting with `1 ⊗ γ`. Some open set of coordinates `c`, containing the coordinates of `m`,
has the property: if the
element with coordinates `c` in the symmetric centralizer is a unit, it equals `t m τ(t)` for
a unit `t` commuting with `1 ⊗ γ`. -/
theorem exists_isOpen_symmetricCentralizer_congruent [FiniteDimensional F B]
    (k : Type*) [NontriviallyNormedField k] [CompleteSpace k] [Algebra F k] (h2 : (2 : k) ≠ 0)
    (m : (k ⊗[F] B)ˣ) (hm : τ.baseChange k (m : k ⊗[F] B) = m)
    (hmg : (m : k ⊗[F] B) * ((1 : k) ⊗ₜ[F] γ) = ((1 : k) ⊗ₜ[F] γ) * m) :
    ∃ O : Set (J → k), IsOpen O ∧ (∃ c₀ ∈ O, symmetricCentralizerCoord τ γ e k c₀ = m) ∧ ∀ c ∈ O,
      IsUnit (symmetricCentralizerCoord τ γ e k c) →
        ∃ t : (k ⊗[F] B)ˣ, (t : k ⊗[F] B) * ((1 : k) ⊗ₜ[F] γ) = ((1 : k) ⊗ₜ[F] γ) * t ∧
          symmetricCentralizerCoord τ γ e k c =
            (t : k ⊗[F] B) * m * τ.baseChange k (t : k ⊗[F] B) := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_symmetricCentralizerCoord_eq τ γ e k (m : k ⊗[F] B) hm hmg
  let b := Module.finBasis k (k ⊗[F] B)
  obtain ⟨U, hU, h1U, hsq⟩ := Landherr.exists_isOpen_mul_self_eq b h2
  let f : (J → k) →ₗ[k] (Fin (Module.finrank k (k ⊗[F] B)) → k) :=
    b.equivFun.toLinearMap ∘ₗ (LinearMap.mulLeft k ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B)) ∘ₗ
      symmetricCentralizerCoord τ γ e k
  have hf : Continuous f := f.continuous_of_finiteDimensional
  refine ⟨f ⁻¹' U, hU.preimage hf, ⟨c₀, ?_, hc₀⟩, fun c hc hunit => ?_⟩
  · change b.equivFun (((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) * symmetricCentralizerCoord τ γ e k c₀) ∈ U
    rw [hc₀, Units.inv_mul]
    exact h1U
  have hgm : Commute ((1 : k) ⊗ₜ[F] γ) (m : k ⊗[F] B) := hmg.symm
  have hgΦ : Commute ((1 : k) ⊗ₜ[F] γ) (symmetricCentralizerCoord τ γ e k c) :=
    (symmetricCentralizerCoord_mul_comm τ γ e k c).symm
  have hminv : τ.baseChange k ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) =
      ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) := by
    have h : τ.baseChange k ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) * (m : k ⊗[F] B) = 1 := by
      conv_lhs => rw [← hm]
      rw [← (τ.baseChange k).map_mul, Units.mul_inv, (τ.baseChange k).map_one]
    calc τ.baseChange k ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B)
        = τ.baseChange k ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) * (m : k ⊗[F] B) *
            ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) := by rw [h, one_mul]
  obtain ⟨u, hu⟩ : ∃ u : k ⊗[F] B,
      u = ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) * symmetricCentralizerCoord τ γ e k c := ⟨_, rfl⟩
  have huU : b.equivFun u ∈ U := by rw [hu]; exact hc
  obtain ⟨r, hr, hrr⟩ := hsq u huU
  have hτu : τ.baseChange k u = (m : k ⊗[F] B) * u * ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) := by
    rw [hu, (τ.baseChange k).map_mul, symmetricCentralizerCoord_baseChange τ γ e k c, hminv,
      ← mul_assoc, Units.mul_inv, one_mul]
  have hgu : Commute ((1 : k) ⊗ₜ[F] γ) u := by
    rw [hu]
    exact hgm.units_inv_right.mul_right hgΦ
  have hcommAdj : ∀ x ∈ Algebra.adjoin k {u}, ∀ y ∈ Algebra.adjoin k {u}, Commute x y :=
    fun x hx y hy => Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact (Algebra.commute_of_mem_adjoin_self hx).symm
  have hadj : ∀ z ∈ Algebra.adjoin k {u},
      τ.baseChange k z = (m : k ⊗[F] B) * z * ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B) ∧
        Commute ((1 : k) ⊗ₜ[F] γ) z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ⟨hτu, hgu⟩
    | algebraMap a =>
      refine ⟨?_, (Algebra.commutes a _).symm⟩
      rw [(τ.baseChange k).map_algebraMap, ← Algebra.commutes, mul_assoc, Units.mul_inv,
        mul_one]
    | add x y _ _ hx hy =>
      refine ⟨?_, hx.2.add_right hy.2⟩
      rw [(τ.baseChange k).map_add, hx.1, hy.1, mul_add, add_mul]
    | mul x y hx' hy' hx hy =>
      refine ⟨?_, hx.2.mul_right hy.2⟩
      rw [(τ.baseChange k).map_mul, hx.1, hy.1, (hcommAdj x hx' y hy').eq]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
  obtain ⟨hτr, hgr⟩ := hadj r hr
  have hu_unit : IsUnit u := by
    rw [hu]
    exact (Units.isUnit _).mul hunit
  have hr_unit : IsUnit r := ((Commute.refl r).isUnit_mul_iff.mp (hrr ▸ hu_unit)).1
  have hτt : τ.baseChange k ((m : k ⊗[F] B) * r * ((m⁻¹ : (k ⊗[F] B)ˣ) : k ⊗[F] B)) = r := by
    rw [(τ.baseChange k).map_mul, (τ.baseChange k).map_mul, hminv, hm, hτr]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  refine ⟨m * hr_unit.unit * m⁻¹, ?_, ?_⟩
  · simp only [Units.val_mul, IsUnit.unit_spec]
    exact ((hgm.mul_right hgr).mul_right hgm.units_inv_right).eq.symm
  · simp only [Units.val_mul, IsUnit.unit_spec]
    rw [hτt]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [hrr, hu, Units.mul_inv_cancel_left]


/-- Box form of `exists_isOpen_symmetricCentralizer_congruent`: there are open nonempty sets
`W j` of coordinates such that every coordinate vector `c` with `c j ∈ W j` for all `j` is
nonzero and, if the corresponding element is a unit, it equals `t m τ(t)` for a unit `t`
commuting with `1 ⊗ γ`. -/
theorem exists_isOpen_coord_symmetricCentralizer_congruent [FiniteDimensional F B] [Nontrivial B]
    (k : Type*) [NontriviallyNormedField k] [CompleteSpace k] [Algebra F k] (h2 : (2 : k) ≠ 0)
    (m : (k ⊗[F] B)ˣ) (hm : τ.baseChange k (m : k ⊗[F] B) = m)
    (hmg : (m : k ⊗[F] B) * ((1 : k) ⊗ₜ[F] γ) = ((1 : k) ⊗ₜ[F] γ) * m) :
    ∃ W : J → Set k, (∀ j, IsOpen (W j) ∧ (W j).Nonempty) ∧ ∀ c : J → k, (∀ j, c j ∈ W j) →
      c ≠ 0 ∧ (IsUnit (symmetricCentralizerCoord τ γ e k c) →
        ∃ t : (k ⊗[F] B)ˣ, (t : k ⊗[F] B) * ((1 : k) ⊗ₜ[F] γ) = ((1 : k) ⊗ₜ[F] γ) * t ∧
          symmetricCentralizerCoord τ γ e k c =
            (t : k ⊗[F] B) * m * τ.baseChange k (t : k ⊗[F] B)) := by
  classical
  obtain ⟨O, hO, ⟨c₀, hc₀O, hc₀⟩, hprop⟩ :=
    exists_isOpen_symmetricCentralizer_congruent τ γ e k h2 m hm hmg
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc₀
    exact m.ne_zero hc₀.symm
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, c₀ j₀ ≠ 0 := by
    by_contra! h
    exact hc₀0 (funext h)
  obtain ⟨W, hW, hWO⟩ := isOpen_pi_iff'.mp hO c₀ hc₀O
  refine ⟨fun j => if j = j₀ then W j ∩ {a | a ≠ 0} else W j, fun j => ?_, fun c hc => ?_⟩
  · by_cases hj : j = j₀
    · subst hj
      simp only [ite_true]
      exact ⟨(hW j).1.inter isOpen_ne, c₀ j, (hW j).2, hj₀⟩
    · simp only [hj, ite_false]
      exact ⟨(hW j).1, c₀ j, (hW j).2⟩
  have hcW : ∀ j, c j ∈ W j := fun j => by
    have := hc j
    by_cases hj : j = j₀
    · simp only [hj, ite_true] at this
      rw [hj]
      exact this.1
    · simpa only [hj, ite_false] using this
  refine ⟨fun h0 => ?_, hprop c (hWO (Set.mem_univ_pi.mpr hcW))⟩
  have := hc j₀
  simp only [ite_true] at this
  exact this.2 (by rw [h0]; rfl)

end Langlands.CentralSimple
