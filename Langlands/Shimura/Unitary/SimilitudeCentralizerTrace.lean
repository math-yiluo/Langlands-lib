import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints
import Langlands.Shimura.Unitary.RationalTrace

/-! # Regular trace on a similitude centralizer in a division algebra -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Algebra

variable {k B A : Type*} [Field k] [DivisionRing B] [Ring A] [Nontrivial A]
  [Algebra k B] [Algebra k A] [Module.Finite k A] [Module.Finite k B]

/-- In a basis over the division subalgebra, its left multiplication has
one copy of its regular representation on each coefficient. -/
theorem exists_regularTrace_mul_of_divisionSubalgebra (i : B →ₐ[k] A) :
    ∃ r : ℕ, 0 < r ∧ Module.finrank k A = Module.finrank k B * r ∧
      ∀ b : B, regularTrace k A (i b) = (r : k) * regularTrace k B b := by
  classical
  let : Module B A := Module.compHom A i.toRingHom
  have hsmul (b : B) (a : A) : b • a = i b * a := rfl
  let : IsScalarTower k B A := ⟨fun z b a => by
    rw [hsmul, hsmul, map_smul, smul_mul_assoc]⟩
  let : Module.Finite B A := Module.Finite.of_restrictScalars_finite k B A
  let r := Module.finrank B A
  let c := Module.finBasis B A
  let a := Module.finBasis k B
  refine ⟨r, Module.finrank_pos, ?_, ?_⟩
  · rw [Module.finrank_eq_card_basis (a.smulTower c), Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  · intro b
    rw [regularTrace_apply, LinearMap.trace_eq_matrix_trace k (a.smulTower c),
      regularTrace_apply, LinearMap.trace_eq_matrix_trace k a]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
    have hentry (p : Fin (Module.finrank k B) × Fin r) :
        (a.smulTower c).repr (i b * (a.smulTower c) p) p = a.repr (b * a p.1) p.1 := by
      rw [Module.Basis.smulTower_apply, Module.Basis.smulTower_repr]
      have h : i b * (a p.1 • c p.2) = (b * a p.1) • c p.2 := by rw [hsmul, hsmul, map_mul, mul_assoc]
      rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    simp only [hentry, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rfl

/-- The scalar relation between regular traces extends to every commutative
scalar algebra. -/
theorem regularTrace_mul_baseChange (i : B →ₐ[k] A) (r : ℕ)
    (h : ∀ b, regularTrace k A (i b) = (r : k) * regularTrace k B b)
    (R : Type*) [CommRing R] [Algebra k R] (x : R ⊗[k] B) :
    regularTrace R (R ⊗[k] A) (Algebra.TensorProduct.map (AlgHom.id R R) i x) =
      (r : R) * regularTrace R (R ⊗[k] B) x := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have hs (y : A) : (s ⊗ₜ[k] y) = s • ((1 : R) ⊗ₜ[k] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hs' (y : B) : (s ⊗ₜ[k] y) = s • ((1 : R) ⊗ₜ[k] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hs (i b), hs' b]
    simp only [map_smul, regularTrace_one_tmul, h, map_mul, map_natCast, smul_eq_mul]
    ring
  | add y z hy hz => simp only [map_add, hy, hz, mul_add]

end Langlands.Algebra

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple

variable {k A : Type*} [Field k] [DivisionRing A] [Algebra k A]
  (σ : AlgebraInvolution k A) (γ : σ.similitudes)

/-- The ordinary centralizer algebra in a division algebra is again a
division algebra, since the inverse of a commuting unit commutes. -/
@[instance_reducible]
def similitudeCentralizerDivisionRing : DivisionRing (σ.similitudeCentralizerAlgebra γ) :=
  DivisionRing.ofIsUnitOrEqZero fun b => by
    by_cases h : b = 0
    · exact Or.inr h
    · have hval : b.val ≠ 0 := fun h' => h (Subtype.ext h')
      let u := Units.mk0 b.val hval
      let e := elementCentralizerUnits (F := k) (σ.underlyingUnit γ)
      have hu : u ∈ Subgroup.centralizer ({σ.underlyingUnit γ} : Set Aˣ) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        apply Units.ext
        exact ((σ.mem_similitudeCentralizerAlgebra_iff γ b.val).mp b.property).eq.symm
      let v := e.symm ⟨u, hu⟩
      refine Or.inl ⟨v, Subtype.ext ?_⟩
      have h' := congrArg (fun z => (z.val : A)) (e.apply_symm_apply ⟨u, hu⟩)
      exact h'

end Langlands.Shimura.AlgebraInvolution
