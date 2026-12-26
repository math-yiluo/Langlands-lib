import Langlands.Endoscopy.Parameter.HyperbolicPair
import Langlands.Endoscopy.Parameter.ParityMatrix
import Langlands.Endoscopy.Parameter.BlockDiagonal
import Mathlib.RingTheory.Radical.Basic

/-! # Direct sums of Arthur parameters and a hyperbolic form on a repeated block

The direct sum of two Arthur parameters is the block-diagonal matrix
representation, reindexed on `Fin (m + n)`. Its trace and determinant are the
sum and product of those of the summands, and a direct sum of two parameters
of the same parity has that parity. The theorem `hyperbolicPair` proves
`HyperbolicPairStatement` with the sum `ρ ⊕ (σ ⊕ σ)`, where the repeated
conjugate self-dual block carries an off-diagonal Gram matrix of the given
sign. -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix LocalKind Polynomial
universe u

namespace HyperbolicPair
variable {m n : ℕ}

private abbrev reord := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := m) (n := n))

/-- The block-diagonal matrix with blocks `X` and `Y`, reindexed on `Fin (m + n)`
by `finSumFinEquiv`. -/
def diagSum (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℂ :=
  reindexAlgEquiv ℂ ℂ finSumFinEquiv (fromBlocks X 0 0 Y)

/-- Block-diagonal matrices multiply blockwise. -/
theorem diagSum_mul (X X' : Matrix (Fin m) (Fin m) ℂ)
    (Y Y' : Matrix (Fin n) (Fin n) ℂ) :
    diagSum (X * X') (Y * Y') = diagSum X Y * diagSum X' Y' := by
  unfold diagSum
  rw [← map_mul, fromBlocks_multiply]
  simp

/-- The block-diagonal matrix with identity blocks is the identity. -/
theorem diagSum_one : diagSum (1 : Matrix (Fin m) (Fin m) ℂ)
    (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by rw [diagSum, fromBlocks_one, map_one]

/-- Transposition acts blockwise on block-diagonal matrices. -/
theorem diagSum_transpose (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    (diagSum X Y)ᵀ = diagSum Xᵀ Yᵀ := by
  change reord (fromBlocks X 0 0 Y)ᵀ = _
  rw [fromBlocks_transpose, transpose_zero, transpose_zero]
  rfl

/-- The block-diagonal embedding `GL_m × GL_n → GL_{m+n}`. -/
def sumGL : ComplexGL m × ComplexGL n →* ComplexGL (m+n) where
  toFun z := ⟨diagSum z.1.val z.2.val, diagSum z.1.inv z.2.inv,
    by rw [← diagSum_mul, Units.val_inv, Units.val_inv, diagSum_one],
    by rw [← diagSum_mul, Units.inv_val, Units.inv_val, diagSum_one]⟩
  map_one' := Units.ext diagSum_one
  map_mul' _ _ := Units.ext (diagSum_mul _ _ _ _)

/-- The matrix of `sumGL (X, Y)` is the block-diagonal matrix of `X` and `Y`. -/
theorem sumGL_val (z : ComplexGL m × ComplexGL n) :
    (sumGL z).val = diagSum z.1.val z.2.val := rfl

/-- The trace of a block-diagonal matrix is the sum of the traces of its blocks. -/
theorem sumTrace (X : ComplexGL m) (Y : ComplexGL n) :
    trace (sumGL (X,Y)).val = trace X.val + trace Y.val := by
  change ∑ i, (fromBlocks X.val 0 0 Y.val) (finSumFinEquiv.symm i) (finSumFinEquiv.symm i) = _
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun i => (fromBlocks X.val 0 0 Y.val) i i),
    Fintype.sum_sum_type]
  rfl

/-- The determinant of a block-diagonal matrix is the product of the determinants
of its blocks. -/
theorem sumDet (X : ComplexGL m) (Y : ComplexGL n) :
    (sumGL (X,Y)).val.det = X.val.det * Y.val.det := by
  change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks X.val 0 0 Y.val)).det = _
  rw [det_reindex_self, det_fromBlocks_zero₂₁]

private theorem continuous_diagSum : Continuous (fun z : Matrix (Fin m) (Fin m) ℂ ×
    Matrix (Fin n) (Fin n) ℂ => diagSum z.1 z.2) := by
  apply continuous_matrix
  intro i j
  change Continuous fun z : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ =>
    fromBlocks z.1 0 0 z.2 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;>
    fun_prop

private theorem continuous_sumGL : Continuous (sumGL (m := m) (n := n)) := by
  apply Units.continuous_iff.mpr
  exact ⟨continuous_diagSum.comp ((Units.continuous_val.comp continuous_fst).prodMk
      (Units.continuous_val.comp continuous_snd)),
    continuous_diagSum.comp ((Units.continuous_coe_inv.comp continuous_fst).prodMk
      (Units.continuous_coe_inv.comp continuous_snd))⟩

open UniqueFactorizationMonoid in
private theorem semisimple_diagSum {X : Matrix (Fin m) (Fin m) ℂ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (hx : Module.End.IsSemisimple (toLin' X)) (hy : Module.End.IsSemisimple (toLin' Y)) :
    Module.End.IsSemisimple (toLin' (diagSum X Y)) := by
  let p := minpoly ℂ (toLin' X)
  let q := minpoly ℂ (toLin' Y)
  have hn : p*q ≠ 0 := mul_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
  have ha : p ∣ radical (p*q) := (dvd_radical_iff hx.minpoly_squarefree.isRadical hn).mpr
    (dvd_mul_right _ _)
  have hb : q ∣ radical (p*q) := (dvd_radical_iff hy.minpoly_squarefree.isRadical hn).mpr
    (dvd_mul_left _ _)
  have ax : aeval X (radical (p*q)) = 0 := by
    obtain ⟨r, hr⟩ := ha
    rw [hr, map_mul, show aeval X p = 0 from aeval_minpoly_toLin' X, zero_mul]
  have ay : aeval Y (radical (p*q)) = 0 := by
    obtain ⟨r, hr⟩ := hb
    rw [hr, map_mul, show aeval Y q = 0 from aeval_minpoly_toLin' Y, zero_mul]
  apply isSemisimple_toLin'_of_aeval (squarefree_radical (a := p*q))
  rw [diagSum, aeval_algHom_apply, aeval_fromBlocks_zero, ax, ay, fromBlocks_zero, map_zero]

variable {W : Type u} [Group W] [TopologicalSpace W] {k : LocalKind}

/-- The direct sum of two Arthur parameters: the composite of `ρ × σ` with the
block-diagonal embedding `sumGL`. -/
def sumRep (ρ : ARep k W m) (σ : ARep k W n) : ARep k W (m+n) := by
  refine ⟨sumGL.comp (ρ.val.prod σ.val), ⟨fun w => semisimple_diagSum (ρ.property.1.1 w)
    (σ.property.1.1 w), continuous_sumGL.comp (ρ.property.1.2.1.prodMk σ.property.1.2.1), ?_⟩, ?_⟩
  · intro i j
    change ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ, ∀ d a : SL₂,
      fromBlocks (ρ.val (deligneIn k W d,a)).val 0 0 (σ.val (deligneIn k W d,a)).val
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = MvPolynomial.eval (jointEntries d a) p
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
    · exact ρ.property.1.2.2 _ _
    · exact ⟨0, fun _ _ => (map_zero _).symm⟩
    · exact ⟨0, fun _ _ => (map_zero _).symm⟩
    · exact σ.property.1.2.2 _ _
  · have hc := (IsCompact.prod ρ.property.2 σ.property.2).image continuous_sumGL
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hc.isClosed
    rintro _ ⟨w,rfl⟩
    exact ⟨(aWeil ρ.val w,aWeil σ.val w), ⟨subset_closure ⟨w,rfl⟩, subset_closure ⟨w,rfl⟩⟩, rfl⟩

/-- The value of a direct sum of Arthur parameters at a source element. -/
theorem sumRep_apply (ρ : ARep k W m) (σ : ARep k W n) (g : ASource k W) :
    (sumRep ρ σ).val g = sumGL (ρ.val g, σ.val g) := rfl

variable {Γ : Type u} [Group Γ] {D : ConjugationData Γ} {ε : ℂ}
    {ρ : Γ →* ComplexGL m} {σ : Γ →* ComplexGL n}

/-- A direct sum of two representations with Gram matrices of the same sign has
that sign, with the block-diagonal Gram matrix. -/
theorem sumParity (hρ : HasMatrixParity D ρ ε) (hσ : HasMatrixParity D σ ε) :
    HasMatrixParity D (sumGL.comp (ρ.prod σ)) ε := by
  obtain ⟨he, A, ha, pa⟩ := hρ
  obtain ⟨_, B, hb, pb⟩ := hσ
  refine ⟨he, sumGL (A, B), ?_, ?_⟩
  · intro g
    change (diagSum (ρ (D.c g)).val (σ (D.c g)).val)ᵀ * diagSum A.val B.val *
      diagSum (ρ g).val (σ g).val = diagSum A.val B.val
    rw [diagSum_transpose, ← diagSum_mul, ← diagSum_mul, ha, hb]
  · change (diagSum A.val B.val)ᵀ = ε • (diagSum A.val B.val * diagSum (ρ D.d).val (σ D.d).val)
    rw [diagSum_transpose, ← diagSum_mul, pa, pb, diagSum, diagSum, ← map_smul,
      fromBlocks_smul, smul_zero, smul_zero]

private theorem invGram {A : ComplexGL n}
    (h : ∀ g, A.val * (σ g).val = (((σ (D.c g))⁻¹).val)ᵀ * A.val) (g : Γ) :
    (σ (D.c g)).valᵀ * A.val * (σ g).val = A.val := by
  rw [mul_assoc, h, ← mul_assoc, ← transpose_mul]
  simp

private theorem pairParity (he : ε = 1 ∨ ε = -1) (hσ : IsConjugateSelfDual D σ) :
    HasMatrixParity D (sumGL.comp (σ.prod σ)) ε := by
  obtain ⟨A, hA⟩ := hσ
  have ha := invGram hA
  let B := ε • (A.val * (σ D.d).val)ᵀ
  have hu : IsUnit B := by
    unfold B
    rcases he with rfl|rfl <;> simp
  have hb (g : Γ) : (σ (D.c g)).valᵀ * B * (σ g).val = B := by
    let z := D.c.symm g
    have hz : D.c z = g := D.c.apply_symm_apply _
    have eq : D.d * D.c g = z * D.d := by
      rw [← hz, D.twice, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have eq' : (σ D.d).val * (σ (D.c g)).val = (σ z).val * (σ D.d).val := by
      change (σ D.d * σ (D.c g)).val = (σ z * σ D.d).val
      rw [← map_mul, eq, map_mul]
    have hi := ha z
    rw [hz] at hi
    unfold B
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    apply transpose_injective
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, mul_assoc A.val,
      eq', ← mul_assoc A.val, ← mul_assoc, ← mul_assoc, hi]
  have hp : A.valᵀ = ε • (B * (σ D.d).val) := by
    have hi := ha D.d
    rw [D.fixed] at hi
    unfold B
    rw [transpose_mul, smul_mul_assoc, smul_smul]
    have ee : ε * ε = 1 := by rcases he with rfl|rfl <;> simp
    rw [ee, one_smul]
    simpa [transpose_mul, mul_assoc] using (congrArg Matrix.transpose hi).symm
  let J : ComplexGL (n+n) := ⟨reord (fromBlocks 0 A.val B 0),
    reord (fromBlocks 0 hu.unit.inv A.inv 0), by
      rw [← map_mul, fromBlocks_multiply, show B * hu.unit.inv = 1 from hu.unit.val_inv]
      simp, by
      rw [← map_mul, fromBlocks_multiply, show hu.unit.inv * B = 1 from hu.unit.inv_val]
      simp⟩
  refine ⟨he, J, ?_, ?_⟩
  · intro g
    change reord (fromBlocks (σ (D.c g)).val 0 0 (σ (D.c g)).val)ᵀ *
      reord (fromBlocks 0 A.val B 0) * reord (fromBlocks (σ g).val 0 0 (σ g).val) = _
    rw [fromBlocks_transpose, transpose_zero, ← map_mul, ← map_mul,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, zero_add, ha, hb]
    rfl
  · change reord (fromBlocks 0 A.val B 0)ᵀ = ε •
      (reord (fromBlocks 0 A.val B 0) * reord (fromBlocks (σ D.d).val 0 0 (σ D.d).val))
    rw [← map_mul, ← map_smul, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_smul]
    have ht : Bᵀ = ε • (A.val * (σ D.d).val) := by
      rw [show B = _ from rfl, transpose_smul, transpose_transpose]
    simp only [zero_mul, mul_zero, zero_add, add_zero, transpose_zero, smul_zero, ht, hp]

private theorem pairDet (hσ : IsConjugateSelfDual (.untwisted Γ) σ) (g : Γ) :
    (σ g).val.det * (σ g).val.det = 1 := by
  obtain ⟨A, hA⟩ := hσ
  have eq : (σ g).valᵀ * A.val * (σ g).val = A.val := invGram hA g
  have det := congrArg Matrix.det eq
  rw [det_mul, det_mul, det_transpose, mul_comm (σ g).val.det, mul_assoc] at det
  exact mul_left_cancel₀ ((isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero (det.trans (mul_one _).symm)

end HyperbolicPair
open HyperbolicPair

/-- `HyperbolicPairStatement` holds: the parameter `ρ ⊕ (σ ⊕ σ)` has parity `ε`,
trace `tr ρ + 2 tr σ`, and, for untwisted data, determinant `det ρ`. -/
theorem hyperbolicPair : HyperbolicPairStatement.{u} := by
  intro W _ _ k m n N h D ρ σ ε he hρ hσ
  subst N
  have hm : HasMatrixParity D ρ.val ε := by
    by_cases h : m = 0
    · subst m
      exact ⟨he, 1, fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · exact (parityMatrix _ _ _ _ _).mp (hρ h)
  refine ⟨sumRep ρ (sumRep σ σ), (parityMatrix _ _ _ _ _).mpr
    (sumParity hm (pairParity he hσ)), ?_, ?_⟩
  · intro g
    change trace (sumGL (ρ.val g, sumGL (σ.val g, σ.val g))).val = _
    rw [sumTrace, sumTrace]
  · intro hD
    subst D
    ext g
    change (sumGL (ρ.val g, sumGL (σ.val g, σ.val g))).val.det = (ρ.val g).val.det
    rw [sumDet, sumDet, pairDet hσ, mul_one]

end Langlands.Endoscopy.Parameter
