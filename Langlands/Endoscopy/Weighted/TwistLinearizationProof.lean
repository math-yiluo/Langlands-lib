import Langlands.Endoscopy.Weighted.TwistLinearization
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Proof of the proper linear realization of a twist from a matrix recurrence -/

noncomputable section

open Topology Polynomial
open scoped Matrix

namespace Langlands.Endoscopy.Weighted.Unramified

namespace TwistLinearization

variable {F : Type*} [Field F] {G : Type*} [Group G] {n : ℕ}

/-- The coefficient algebra `M_n(F) × M_n(F) × F`, with componentwise operations. -/
abbrev Coeff (F : Type*) [Field F] (n : ℕ) : Type _ :=
  Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F × F

/-- The algebra of `d`-term segments of coefficient triples. -/
abbrev Ambient (F : Type*) [Field F] (n d : ℕ) : Type _ := Fin d → Coeff F n

/-- The homomorphism `g ↦ (ρ g, (ρ g)⁻¹ᵀ, 1)`. -/
def coeffHom (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) : G →* Coeff F n where
  toFun g := ((ρ g : Matrix (Fin n) (Fin n) F),
    (((ρ g)⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F).transpose, 1)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, mul_inv_rev, Units.val_mul, Matrix.transpose_mul, Prod.mk_mul_mk, mul_one]

lemma coeffHom_apply (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (g : G) :
    coeffHom ρ g = ((ρ g : Matrix (Fin n) (Fin n) F),
      (((ρ g)⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F).transpose, 1) := rfl

/-- The homomorphism `g ↦ (coeffHom ρ (σ^j g))_{j < d}`. -/
def seqHom (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (d : ℕ) : G →* Ambient F n d where
  toFun g j := coeffHom ρ ((σ : G → G)^[j] g)
  map_one' := by funext j; simp [iterate_map_one]
  map_mul' g h := by funext j; simp [iterate_map_mul]

lemma seqHom_apply (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (d : ℕ) (g : G)
    (j : Fin d) : seqHom σ ρ d g j = coeffHom ρ ((σ : G → G)^[j] g) := rfl

/-- The span of the segments `seqHom σ ρ d g`. -/
abbrev seqSpan (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (d : ℕ) :
    Submodule F (Ambient F n d) :=
  Submodule.span F (Set.range (seqHom σ ρ d))

lemma seqHom_mem (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (d : ℕ) (g : G) :
    seqHom σ ρ d g ∈ seqSpan σ ρ d :=
  Submodule.subset_span ⟨g, rfl⟩

/-- Left multiplication by a segment preserves the span. -/
lemma seqHom_mul_mem (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (d : ℕ) (h : G)
    {x : Ambient F n d} (hx : x ∈ seqSpan σ ρ d) : seqHom σ ρ d h * x ∈ seqSpan σ ρ d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [← map_mul]
    exact seqHom_mem σ ρ d (h * g)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- Left multiplication by `seqHom σ ρ d h` on `seqSpan σ ρ d`. -/
def leftHom (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (d : ℕ) :
    G →* Module.End F (seqSpan σ ρ d) where
  toFun h := (LinearMap.mulLeft F (seqHom σ ρ d h)).restrict
    fun _ hx => seqHom_mul_mem σ ρ d h hx
  map_one' := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    show seqHom σ ρ d 1 * (x : Ambient F n d) = x
    rw [map_one, one_mul]
  map_mul' g h := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    show seqHom σ ρ d (g * h) * (x : Ambient F n d) =
      seqHom σ ρ d g * (seqHom σ ρ d h * (x : Ambient F n d))
    rw [map_mul, mul_assoc]

lemma leftHom_apply_coe (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (d : ℕ) (h : G)
    (x : seqSpan σ ρ d) : ((leftHom σ ρ d h x : seqSpan σ ρ d) : Ambient F n d) =
      seqHom σ ρ d h * x := rfl

/-- The companion shift on `d`-term segments for the recurrence with coefficients of `q`. -/
def shift (q : F[X]) (d : ℕ) : Module.End F (Ambient F n d) :=
  LinearMap.pi fun j : Fin d =>
    if h : (j : ℕ) + 1 < d then LinearMap.proj ⟨j + 1, h⟩
    else -∑ i : Fin d, q.coeff i • LinearMap.proj i

lemma shift_apply (q : F[X]) (d : ℕ) (x : Ambient F n d) (j : Fin d) :
    shift q d x j =
      if h : (j : ℕ) + 1 < d then x ⟨j + 1, h⟩ else -∑ i : Fin d, q.coeff i • x i := by
  simp only [shift, LinearMap.pi_apply]
  split_ifs <;> simp

section Recurrence

variable (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (q : F[X])
  (hq : q.Monic) (h1 : q.eval 1 = 0)
  (hrec : ∀ g : G, ∑ i ∈ q.support, q.coeff i • (ρ ((σ : G → G)^[i] g)).val = 0)

include h1 hrec in
/-- The recurrence holds for all three coordinates of `coeffHom ρ`: for `ρ` by hypothesis, for
the transposed inverse by the hypothesis at `g⁻¹`, and for the constant `1` because `q(1) = 0`. -/
lemma sum_coeff_smul_coeffHom (g : G) :
    ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • coeffHom ρ ((σ : G → G)^[i] g) = 0 := by
  have hsupp : ∀ x : G, ∑ i ∈ Finset.range (q.natDegree + 1),
      q.coeff i • (ρ ((σ : G → G)^[i] x)).val = 0 := by
    intro x
    rw [← hrec x]
    symm
    apply Finset.sum_subset supp_subset_range_natDegree_succ
    intro i _ hi
    rw [Polynomial.notMem_support_iff.mp hi, zero_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [Prod.fst_sum, coeffHom_apply] using hsupp g
  · have := congrArg Matrix.transpose (hsupp g⁻¹)
    simpa [Prod.fst_sum, Prod.snd_sum, coeffHom_apply, Matrix.transpose_sum, iterate_map_inv]
      using this
  · have := h1
    rw [eval_eq_sum_range] at this
    simpa [Prod.snd_sum, coeffHom_apply] using this

include hq h1 hrec in
/-- The companion shift takes the segment of `g` to the segment of `σ g`. -/
lemma shift_seqHom (g : G) :
    shift q q.natDegree (seqHom σ ρ q.natDegree g) = seqHom σ ρ q.natDegree (σ g) := by
  funext j
  rw [shift_apply]
  split_ifs with h
  · simp only [seqHom_apply]
    rw [Function.iterate_succ_apply]
  · have hj : (j : ℕ) + 1 = q.natDegree := by have := j.isLt; omega
    have key := sum_coeff_smul_coeffHom σ ρ q h1 hrec g
    rw [Finset.sum_range_succ, hq.coeff_natDegree, one_smul,
      ← Fin.sum_univ_eq_sum_range] at key
    rw [seqHom_apply, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, hj]
    exact neg_eq_of_add_eq_zero_right key

include hq h1 hrec in
/-- The companion shift preserves `seqSpan σ ρ q.natDegree`. -/
lemma shift_mem {x : Ambient F n q.natDegree} (hx : x ∈ seqSpan σ ρ q.natDegree) :
    shift q q.natDegree x ∈ seqSpan σ ρ q.natDegree := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [shift_seqHom σ ρ q hq h1 hrec]
    exact seqHom_mem σ ρ _ (σ g)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The shift restricted to `seqSpan σ ρ q.natDegree`. -/
def shiftRestrict : Module.End F (seqSpan σ ρ q.natDegree) :=
  (shift q q.natDegree).restrict fun _ hx => shift_mem σ ρ q hq h1 hrec hx

lemma shiftRestrict_apply_coe (x : seqSpan σ ρ q.natDegree) :
    ((shiftRestrict σ ρ q hq h1 hrec x : seqSpan σ ρ q.natDegree) : Ambient F n q.natDegree) =
      shift q q.natDegree x := rfl

/-- The shift intertwines left multiplication by `h` with left multiplication by `σ h`. -/
lemma shiftRestrict_mul_leftHom (h : G) :
    shiftRestrict σ ρ q hq h1 hrec * leftHom σ ρ q.natDegree h =
      leftHom σ ρ q.natDegree (σ h) * shiftRestrict σ ρ q hq h1 hrec := by
  apply LinearMap.ext_on Submodule.span_span_coe_preimage
  rintro ⟨x, hx⟩ ⟨g, rfl⟩
  apply Subtype.ext
  rw [Module.End.mul_apply, Module.End.mul_apply, shiftRestrict_apply_coe, leftHom_apply_coe,
    leftHom_apply_coe, shiftRestrict_apply_coe]
  dsimp only
  rw [← map_mul, shift_seqHom σ ρ q hq h1 hrec, shift_seqHom σ ρ q hq h1 hrec, ← map_mul,
    map_mul σ]

/-- The shift is surjective on the span because `σ` is surjective. -/
lemma shiftRestrict_surjective : Function.Surjective (shiftRestrict σ ρ q hq h1 hrec) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← Submodule.span_span_coe_preimage (s := Set.range (seqHom σ ρ q.natDegree)),
    Submodule.span_le]
  rintro ⟨x, hx⟩ ⟨g, rfl⟩
  refine LinearMap.mem_range.mpr ⟨⟨seqHom σ ρ _ (σ.symm g), seqHom_mem σ ρ _ _⟩, ?_⟩
  apply Subtype.ext
  rw [shiftRestrict_apply_coe]
  dsimp only
  rw [shift_seqHom σ ρ q hq h1 hrec, MulEquiv.apply_symm_apply]

lemma shiftRestrict_pow_apply (i : ℕ) (x : seqSpan σ ρ q.natDegree) (g : G)
    (hx : (x : Ambient F n q.natDegree) = seqHom σ ρ _ g) :
    (((shiftRestrict σ ρ q hq h1 hrec ^ i) x : seqSpan σ ρ q.natDegree) :
      Ambient F n q.natDegree) = seqHom σ ρ _ ((σ : G → G)^[i] g) := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, shiftRestrict_apply_coe, ih,
      shift_seqHom σ ρ q hq h1 hrec, Function.iterate_succ_apply']

/-- The polynomial `q` annihilates the restricted shift. -/
lemma aeval_shiftRestrict : aeval (shiftRestrict σ ρ q hq h1 hrec) q = 0 := by
  apply LinearMap.ext_on Submodule.span_span_coe_preimage
  rintro ⟨x, hx⟩ ⟨g, rfl⟩
  apply Subtype.ext
  rw [aeval_eq_sum_range, LinearMap.zero_apply, Submodule.coe_zero, LinearMap.sum_apply,
    Submodule.coe_sum]
  simp only [LinearMap.smul_apply, Submodule.coe_smul]
  rw [Finset.sum_congr rfl fun i _ => by rw [shiftRestrict_pow_apply σ ρ q hq h1 hrec i _ g rfl]]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, seqHom_apply, Pi.zero_apply]
  rw [Finset.sum_congr rfl fun i _ => by rw [Function.Commute.iterate_iterate_self]]
  exact sum_coeff_smul_coeffHom σ ρ q h1 hrec _

end Recurrence

lemma continuous_coeffHom [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace G]
    {ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ} (hρ : Continuous ρ) : Continuous (coeffHom ρ) := by
  show Continuous fun g => ((ρ g : Matrix (Fin n) (Fin n) F),
    (((ρ g)⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F).transpose, (1 : F))
  exact (Units.continuous_val.comp hρ).prodMk
    (((Units.continuous_coe_inv.comp hρ).matrix_transpose).prodMk continuous_const)

/-- The construction of the realization, over any Hausdorff topological field. -/
theorem exists_realization [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [TopologicalSpace G] (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ) (q : F[X])
    (hσ : Continuous σ) (hρ : IsClosedEmbedding ρ) (hq : q.Monic) (hsep : q.Separable)
    (h1 : q.eval 1 = 0)
    (hrec : ∀ g : G, ∑ i ∈ q.support, q.coeff i • (ρ ((σ : G → G)^[i] g)).val = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ (τ : G →* (Matrix (Fin m) (Fin m) F)ˣ)
      (S : (Matrix (Fin m) (Fin m) F)ˣ),
      IsProperMap (fun g => (τ g).val) ∧
      (Algebra.lmul F (Matrix (Fin m) (Fin m) F) S.val).IsSemisimple ∧
      ∀ g, τ (σ g) = S * τ g * S⁻¹ := by
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  set d := q.natDegree
  have hd : 0 < d := (Polynomial.Monic.natDegree_pos hq).mpr (by rintro rfl; simp at h1)
  let V := seqSpan σ ρ d
  let T := shiftRestrict σ ρ q hq h1 hrec
  let L := leftHom σ ρ d
  let m := Module.finrank F V
  let b : Module.Basis (Fin m) F V := Module.finBasis F V
  let e := LinearMap.toMatrixAlgEquiv b
  have hT : Function.Surjective T := shiftRestrict_surjective σ ρ q hq h1 hrec
  have hTu : IsUnit T :=
    (Module.End.isUnit_iff T).mpr ⟨LinearMap.injective_iff_surjective.mpr hT, hT⟩
  let τ : G →* (Matrix (Fin m) (Fin m) F)ˣ := (e.toRingEquiv.toMonoidHom.comp L).toHomUnits
  let S : (Matrix (Fin m) (Fin m) F)ˣ := (hTu.map e).unit
  have hτ (g : G) : (τ g).val = e (L g) := rfl
  have hS : S.val = e T := rfl
  have he (f : Module.End F V) (x : V) : e f *ᵥ b.repr x = b.repr (f x) :=
    LinearMap.toMatrix_mulVec_repr b b f x
  refine ⟨m, ?_, τ, S, ?_, ?_, ?_⟩
  · -- the span contains the identity segment, which is nonzero
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨seqHom σ ρ d 1, seqHom_mem σ ρ d 1⟩, ?_⟩
    intro h0
    have := congrArg (fun x : V => ((x : Ambient F n d) ⟨0, hd⟩).2.2) h0
    simp at this
  · -- properness
    have hφc : Continuous (seqHom σ ρ d) :=
      continuous_pi fun j => (continuous_coeffHom hρ.continuous).comp (hσ.iterate j)
    have hτc : Continuous fun g => (τ g).val := by
      refine continuous_matrix fun i k => ?_
      obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (b.coord i)
      have key : ∀ g, (τ g).val i k = ℓ (seqHom σ ρ d g * (b k : Ambient F n d)) := by
        intro g
        rw [hτ, LinearMap.toMatrixAlgEquiv_apply, ← Module.Basis.coord_apply, ← hℓ]
        rfl
      simp_rw [key]
      exact (IsModuleTopology.continuous_of_linearMap ℓ).comp (hφc.mul continuous_const)
    let x₁ : V := ⟨seqHom σ ρ d 1, seqHom_mem σ ρ d 1⟩
    let j₀ : Fin d := ⟨0, hd⟩
    let P : (Fin m → F) →ₗ[F] Ambient F n d := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
    let Φ : Matrix (Fin m) (Fin m) F →
        Matrix (Fin n) (Fin n) F × (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ :=
      fun M => ((P (M *ᵥ b.repr x₁) j₀).1, MulOpposite.op (P (M *ᵥ b.repr x₁) j₀).2.1ᵀ)
    have hΦc : Continuous Φ := by
      have hP : Continuous fun M : Matrix (Fin m) (Fin m) F => P (M *ᵥ b.repr x₁) :=
        (LinearMap.continuous_on_pi P).comp (continuous_id.matrix_mulVec continuous_const)
      have h0 := (continuous_apply j₀).comp hP
      exact (continuous_fst.comp h0).prodMk (MulOpposite.continuous_op.comp
        ((continuous_fst.comp (continuous_snd.comp h0)).matrix_transpose))
    have hΦτ : Φ ∘ (fun g => (τ g).val) = Units.embedProduct _ ∘ ρ := by
      funext g
      have hy : P ((τ g).val *ᵥ b.repr x₁) = seqHom σ ρ d g := by
        rw [hτ, he, ← Module.Basis.equivFun_apply]
        simp only [P, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, Submodule.subtype_apply]
        rw [leftHom_apply_coe]
        simp [x₁]
      simp only [Function.comp_apply, Φ, hy, seqHom_apply, j₀, coeffHom_apply,
        Matrix.transpose_transpose, Units.embedProduct_apply]
      simp
    exact isProperMap_of_comp_of_t2 hτc hΦc
      (hΦτ ▸ (Units.isClosedEmbedding_embedProduct.comp hρ).isProperMap)
  · -- semisimplicity
    have haeT : aeval T q = 0 := aeval_shiftRestrict σ ρ q hq h1 hrec
    have haeS : aeval S.val q = 0 := by
      rw [hS, Polynomial.aeval_algHom_apply, haeT, map_zero]
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
    rw [Polynomial.aeval_algHom_apply, haeS, map_zero]
  · -- conjugation
    intro g
    apply eq_mul_inv_of_mul_eq
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hτ, hτ, hS, ← map_mul, ← map_mul]
    exact congrArg e (shiftRestrict_mul_leftHom σ ρ q hq h1 hrec g).symm

end TwistLinearization

universe u v

open TwistLinearization in
/-- A continuous automorphism satisfying a separable recurrence in a closed matrix embedding
is implemented by a semisimple operator in a representation proper in the matrix algebra. -/
theorem twistLinearization : TwistLinearizationStatement.{u, v} := by
  intro F _ _ _ _ _ G _ _ _ σ n ρ q hσ hρ hq hsep _ h1 hrec
  exact exists_realization σ ρ q hσ hρ hq hsep h1 hrec

end Langlands.Endoscopy.Weighted.Unramified
