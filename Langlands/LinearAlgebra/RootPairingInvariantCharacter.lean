import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.RootSystem.Hom
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Langlands.Topology.ComplexCharacterExtension

/-! # Invariant characters with prescribed values on simple roots

Let `P` be a finite root pairing over `ℤ` with weight lattice `M`, let `b` be a base and let `A`
be a set of automorphisms of `P` permuting the simple roots. A function `c` from the simple roots
to `ℂˣ` that is constant along the permutations of `A` is the restriction of a character
`M → ℂˣ` that is invariant under `A`. In the language of a split torus `T` with character lattice
`M`, a point of the adjoint torus fixed by a group of based automorphisms lifts to a fixed point
of `T`.
-/

noncomputable section

open scoped Matrix

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

section Fintype

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The canonical form `B(x, y) = ∑ᵢ ⟨x, αᵢ^∨⟩ ⟨y, αᵢ^∨⟩` is invariant under every automorphism
of the root pairing. -/
theorem rootForm_weightMap_weightMap (e : P.Aut) (x y : M) :
    P.RootForm (e.weightMap x) (e.weightMap y) = P.RootForm x y := by
  rw [rootForm_apply_apply, rootForm_apply_apply, ← Equiv.sum_comp e.indexEquiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx := e.coroot'_weightEquiv i x
  have hy := e.coroot'_weightEquiv i y
  rw [RootPairing.Equiv.weightEquiv_apply] at hx hy
  rw [hx, hy]

variable (b : P.Base)

/-- The Gram matrix of the canonical form on the simple roots. -/
def simpleGram : Matrix b.support b.support ℤ :=
  Matrix.of fun i j => P.RootForm (P.root i) (P.root j)

omit [DecidableEq ι] in
theorem simpleGram_apply (i j : b.support) :
    P.simpleGram b i j = P.RootForm (P.root i) (P.root j) :=
  rfl

omit [DecidableEq ι] in
theorem dotProduct_simpleGram_mulVec (v w : b.support → ℤ) :
    v ⬝ᵥ (P.simpleGram b *ᵥ w) =
      P.RootForm (∑ i, v i • P.root i) (∑ j, w j • P.root j) := by
  simp only [dotProduct, Matrix.mulVec, simpleGram_apply, map_sum, LinearMap.sum_apply,
    map_zsmul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Gram matrix of the simple roots has nonzero determinant: the canonical form is positive
definite on the span of the roots and the simple roots are linearly independent. -/
theorem det_simpleGram_ne_zero : (P.simpleGram b).det ≠ 0 := by
  classical
  intro h
  obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  have hx : P.RootForm (∑ i, v i • P.root i) (∑ i, v i • P.root i) = 0 := by
    rw [← dotProduct_simpleGram_mulVec, hGv, dotProduct_zero]
  have hmem : (∑ i, v i • P.root i) ∈ P.rootSpan ℤ :=
    Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h0 := P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hmem hx
  have hli : LinearIndependent ℤ (fun i : b.support => P.root i) := b.linearIndepOn_root
  funext i
  exact Fintype.linearIndependent_iff.mp hli v h0 i

/-- The Gram matrix of the simple roots over `ℚ`. -/
def simpleGramRat : Matrix b.support b.support ℚ :=
  (Int.castRingHom ℚ).mapMatrix (P.simpleGram b)

theorem isUnit_simpleGramRat : IsUnit (P.simpleGramRat b) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, simpleGramRat, ← RingHom.map_det, isUnit_iff_ne_zero]
  simpa only [eq_intCast, ne_eq, Int.cast_eq_zero] using P.det_simpleGram_ne_zero b

/-- The coefficients of the rational combination of simple roots dual to `φ`. -/
def dualCoefficients (φ : b.support → ℚ) : b.support → ℚ :=
  (P.simpleGramRat b)⁻¹ *ᵥ φ

theorem simpleGramRat_mulVec_dualCoefficients (φ : b.support → ℚ) :
    P.simpleGramRat b *ᵥ P.dualCoefficients b φ = φ := by
  classical
  rw [dualCoefficients, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (P.isUnit_simpleGramRat b)),
    Matrix.one_mulVec]

/-- The rational functional `x ↦ B(x, ∑ⱼ uⱼ αⱼ)` whose values on the simple roots are `φ`. -/
def dualFunctional (φ : b.support → ℚ) : M →+ ℚ where
  toFun x := ∑ j, P.dualCoefficients b φ j * (P.RootForm x (P.root j) : ℚ)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem dualFunctional_apply (φ : b.support → ℚ) (x : M) :
    P.dualFunctional b φ x = ∑ j, P.dualCoefficients b φ j * (P.RootForm x (P.root j) : ℚ) :=
  rfl

theorem dualFunctional_root (φ : b.support → ℚ) (i : b.support) :
    P.dualFunctional b φ (P.root i) = φ i := by
  conv_rhs => rw [← P.simpleGramRat_mulVec_dualCoefficients b φ]
  simp only [dualFunctional_apply, Matrix.mulVec, dotProduct, simpleGramRat,
    RingHom.mapMatrix_apply, Matrix.map_apply, simpleGram_apply, eq_intCast]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The permutation of the simple roots induced by an automorphism preserving the base. -/
def simplePerm (e : P.Aut) (he : ∀ i, i ∈ b.support ↔ e.indexEquiv i ∈ b.support) :
    b.support ≃ b.support :=
  e.indexEquiv.subtypeEquiv he

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem simplePerm_apply_coe (e : P.Aut)
    (he : ∀ i, i ∈ b.support ↔ e.indexEquiv i ∈ b.support) (i : b.support) :
    (P.simplePerm b e he i : ι) = e.indexEquiv i :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem weightMap_root_simplePerm (e : P.Aut)
    (he : ∀ i, i ∈ b.support ↔ e.indexEquiv i ∈ b.support) (i : b.support) :
    e.weightMap (P.root i) = P.root (P.simplePerm b e he i) := by
  rw [simplePerm_apply_coe]
  exact Hom.root_weightMap_apply P P i e.toHom

/-- The dual functional of a function invariant under the permutation of an automorphism
preserving the base is invariant under that automorphism. -/
theorem dualFunctional_weightMap (e : P.Aut)
    (he : ∀ i, i ∈ b.support ↔ e.indexEquiv i ∈ b.support) (φ : b.support → ℚ)
    (hφ : ∀ i, φ (P.simplePerm b e he i) = φ i) (x : M) :
    P.dualFunctional b φ (e.weightMap x) = P.dualFunctional b φ x := by
  classical
  set σ := P.simplePerm b e he
  set u := P.dualCoefficients b φ
  -- `u ∘ σ` solves the same linear system as `u`.
  have hu : u ∘ σ = u := by
    apply Matrix.mulVec_injective_of_isUnit (P.isUnit_simpleGramRat b)
    rw [P.simpleGramRat_mulVec_dualCoefficients b φ]
    funext i
    have h1 := congrFun (P.simpleGramRat_mulVec_dualCoefficients b φ) (σ i)
    rw [hφ] at h1
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct, simpleGramRat, RingHom.mapMatrix_apply,
      Matrix.map_apply, simpleGram_apply, Function.comp_apply]
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← P.weightMap_root_simplePerm b e he, ← P.weightMap_root_simplePerm b e he,
      P.rootForm_weightMap_weightMap]
  have hroot : ∀ j : b.support,
      P.RootForm (e.weightMap x) (P.root (σ j)) = P.RootForm x (P.root j) := by
    intro j
    rw [← P.weightMap_root_simplePerm b e he, P.rootForm_weightMap_weightMap]
  rw [dualFunctional_apply, dualFunctional_apply, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hroot j]
  exact congrArg (· * _) (congrFun hu j)

end Fintype

variable [Finite ι] (b : P.Base)

/-- **Invariant characters with prescribed values on the simple roots.** Let `A` be a set of
automorphisms of the finite root pairing `P` over `ℤ`, each permuting the simple roots of the base
`b`, and let `c` be a function on the roots, with values in `ℂˣ`, that is constant along these
permutations on the simple roots. Then some character `t : M → ℂˣ` invariant under `A` takes the
value `c i` at every simple root `αᵢ`. -/
theorem exists_invariant_character_of_simple (A : Set P.Aut)
    (hA : ∀ e ∈ A, ∀ i, i ∈ b.support ↔ e.indexEquiv i ∈ b.support)
    (c : ι → ℂˣ) (hc : ∀ e ∈ A, ∀ i ∈ b.support, c (e.indexEquiv i) = c i) :
    ∃ t : Multiplicative M →* ℂˣ,
      (∀ e ∈ A, ∀ x, t (Multiplicative.ofAdd (e.weightMap x)) = t (Multiplicative.ofAdd x)) ∧
      ∀ i ∈ b.support, t (Multiplicative.ofAdd (P.root i)) = c i := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  -- The subgroup generated by the differences `e x - x`.
  let H : Subgroup (Multiplicative M) := Subgroup.closure
    {g | ∃ e ∈ A, ∃ x : M, g = Multiplicative.ofAdd (e.weightMap x - x)}
  -- Every invariant functional vanishes on `H`.
  have hvan : ∀ φ : b.support → ℚ,
      (∀ e (he : e ∈ A), ∀ i, φ (P.simplePerm b e (hA e he) i) = φ i) →
      ∀ g ∈ H, P.dualFunctional b φ (Multiplicative.toAdd g) = 0 := by
    intro φ hφ g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨e, he, x, rfl⟩ := hg
      rw [toAdd_ofAdd, map_sub, P.dualFunctional_weightMap b e (hA e he) φ (hφ e he), sub_self]
    | one => simp
    | mul g h _ _ hg hh => rw [toAdd_mul, map_add, hg, hh, add_zero]
    | inv g _ hg => rw [toAdd_inv, map_neg, hg, neg_zero]
  -- The combination of simple roots with integer coefficients.
  let comb : Multiplicative (b.support → ℤ) →* Multiplicative M :=
    (Fintype.linearCombination ℤ (fun i : b.support => P.root i)).toAddMonoidHom.toMultiplicative
  have comb_apply : ∀ n, Multiplicative.toAdd (comb n) =
      ∑ i, Multiplicative.toAdd n i • P.root i := fun n =>
    Fintype.linearCombination_apply ℤ _ _
  let ψ : Multiplicative (b.support → ℤ) →* Multiplicative M ⧸ H :=
    (QuotientGroup.mk' H).comp comb
  -- The values of `c` on integer combinations of simple roots.
  let η : Multiplicative (b.support → ℤ) →* ℂˣ :=
    { toFun := fun n => ∏ i : b.support, c i ^ Multiplicative.toAdd n i
      map_one' := by simp
      map_mul' := fun m n => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  -- The kernel of `ψ` lies in the kernel of `η`.
  have hker : ψ.ker ≤ η.ker := by
    intro n hn
    rw [MonoidHom.mem_ker] at hn ⊢
    have hH : comb n ∈ H := (QuotientGroup.eq_one_iff _).mp hn
    -- For each value `v`, the coefficients over the simple roots with `c i = v` sum to zero.
    have hsum : ∀ v : ℂˣ, ∑ i ∈ Finset.univ.filter (fun i : b.support => c i = v),
        Multiplicative.toAdd n i = 0 := by
      intro v
      let φ : b.support → ℚ := fun i => if c i = v then 1 else 0
      have hφ : ∀ e (he : e ∈ A), ∀ i, φ (P.simplePerm b e (hA e he) i) = φ i := by
        intro e he i
        simp only [φ, simplePerm_apply_coe, hc e he i i.property]
      have h0 := hvan φ hφ _ hH
      rw [comb_apply, map_sum] at h0
      simp only [map_zsmul, P.dualFunctional_root b φ, zsmul_eq_mul, φ, mul_ite, mul_one,
        mul_zero] at h0
      rw [← Finset.sum_filter] at h0
      exact_mod_cast h0
    have hz : ∀ (s : Finset b.support) (f : b.support → ℤ) (a : ℂˣ),
        ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
      intro s f a
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
    change ∏ i : b.support, c i ^ Multiplicative.toAdd n i = 1
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ.image fun i : b.support => c i)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
      hz, hsum v, zpow_zero]
  -- Extend from the image of the simple roots to the whole quotient.
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension
    (QuotientGroup.kerLift ψ) (QuotientGroup.kerLift_injective ψ)
    (QuotientGroup.lift ψ.ker η hker)
  refine ⟨χ.comp (QuotientGroup.mk' H), fun e he x => ?_, fun i hi => ?_⟩
  · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    congr 1
    refine QuotientGroup.eq.mpr ?_
    have hd : (Multiplicative.ofAdd (e.weightMap x))⁻¹ * Multiplicative.ofAdd x =
        (Multiplicative.ofAdd (e.weightMap x - x))⁻¹ := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, neg_sub]
      abel
    rw [hd]
    exact H.inv_mem (Subgroup.subset_closure ⟨e, he, x, rfl⟩)
  · have hcomb : comb (Multiplicative.ofAdd (Pi.single ⟨i, hi⟩ 1)) =
        Multiplicative.ofAdd (P.root i) := by
      apply Multiplicative.toAdd.injective
      rw [comb_apply, toAdd_ofAdd]
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have h1 := congrArg (fun f => f (QuotientGroup.mk (Multiplicative.ofAdd
      (Pi.single (⟨i, hi⟩ : b.support) (1 : ℤ))))) hχ
    simp only [MonoidHom.comp_apply, QuotientGroup.kerLift_mk, QuotientGroup.lift_mk] at h1
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← hcomb]
    change χ (ψ _) = c i
    rw [h1]
    change ∏ j : b.support, c j ^ ((Pi.single (⟨i, hi⟩ : b.support) (1 : ℤ) : b.support → ℤ) j) = c i
    rw [Finset.prod_eq_single ⟨i, hi⟩ (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp

end RootPairing
