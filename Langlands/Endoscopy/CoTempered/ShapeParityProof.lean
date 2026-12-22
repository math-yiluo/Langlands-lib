import Langlands.Endoscopy.CoTempered.MixedRows
import Langlands.Endoscopy.Parameter.ParityUniqueness
import Langlands.Endoscopy.Parameter.InvariantGramParityProof
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Endoscopy.Parameter.ParityMatrix
import Langlands.Endoscopy.Parameter.TensorParity
import Langlands.Weil.Representation.IrreducibleCharacter
import Langlands.LinearAlgebra.IrreducibleRepresentationSpan

/-! # The parity of the base of a block of shape `φ₀ ⊠ S₂` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Matrix
open scoped Kronecker

universe u

namespace ShapeParity

section Matrices

variable {m n : ℕ}

/-- The trace of a Kronecker product is the product of the traces. -/
theorem trace_tensorMatrix (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    trace (tensorMatrix X Y) = trace X * trace Y := by
  unfold tensorMatrix
  rw [coe_reindexAlgEquiv, ← trace_kronecker]
  simp only [trace, diag, reindex_apply, submatrix_apply]
  exact finProdFinEquiv.symm.sum_comp fun i => (X ⊗ₖ Y) i i

/-- Kronecker multiplication `tensorMatrix` as a bilinear map. -/
def tensorBilin (m n : ℕ) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
    Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  LinearMap.mk₂ ℂ tensorMatrix
    (fun X X' Y => by simp only [tensorMatrix, add_kronecker, map_add])
    (fun c X Y => by simp only [tensorMatrix, smul_kronecker, map_smul])
    (fun X Y Y' => by simp only [tensorMatrix, kronecker_add, map_add])
    (fun c X Y => by simp only [tensorMatrix, kronecker_smul, map_smul])

/-- The Kronecker product of two matrix units is a matrix unit. -/
theorem tensorMatrix_single (i j : Fin m) (k l : Fin n) (c : ℂ) :
    tensorMatrix (single i j c) (single k l 1) =
      single (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) c := by
  unfold tensorMatrix
  rw [coe_reindexAlgEquiv, single_kronecker_single, reindex_apply, submatrix_single_equiv,
    mul_one]
  rfl

/-- If two families of square matrices span all matrices, so do their Kronecker products. -/
theorem span_tensorMatrix {P : Set (Matrix (Fin m) (Fin m) ℂ)}
    {Q : Set (Matrix (Fin n) (Fin n) ℂ)} (hP : Submodule.span ℂ P = ⊤)
    (hQ : Submodule.span ℂ Q = ⊤) :
    Submodule.span ℂ (Set.image2 tensorMatrix P Q) = ⊤ := by
  have h := Submodule.map₂_span_span ℂ (tensorBilin m n) P Q
  rw [hP, hQ] at h
  change _ = Submodule.span ℂ (Set.image2 tensorMatrix P Q) at h
  rw [← h, eq_top_iff]
  intro M _
  rw [matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  have hab : single a b (M a b) = tensorBilin m n
      (single (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 (M a b))
      (single (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 1) := by
    change _ = tensorMatrix _ _
    rw [tensorMatrix_single, Prod.mk.eta, Prod.mk.eta, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  rw [hab]
  exact Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top

/-- The matrices of `SL₂(ℂ)` span all `2 × 2` matrices. -/
theorem span_SL₂ :
    Submodule.span ℂ (Set.range fun a : SL₂ => (a : Matrix (Fin 2) (Fin 2) ℂ)) = ⊤ := by
  set S := Submodule.span ℂ (Set.range fun a : SL₂ => (a : Matrix (Fin 2) (Fin 2) ℂ))
  have mem (a : SL₂) : (a : Matrix (Fin 2) (Fin 2) ℂ) ∈ S := Submodule.subset_span ⟨a, rfl⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ S := by
    simpa using mem 1
  let U : SL₂ := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
  let L : SL₂ := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩
  let T : SL₂ := ⟨!![2, 0; 0, 1/2], by norm_num [det_fin_two]⟩
  have e01 : single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) ∈ S := by
    have h : single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U]
    rw [h]
    exact S.sub_mem (mem U) h1
  have e10 : single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) ∈ S := by
    have h : single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) = (L : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L]
    rw [h]
    exact S.sub_mem (mem L) h1
  have e00 : single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ∈ S := by
    have h : single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) =
        (2 / 3 : ℂ) • ((T : Matrix (Fin 2) (Fin 2) ℂ) - (1 / 2 : ℂ) • 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [T, single_apply]
    rw [h]
    exact S.smul_mem _ (S.sub_mem (mem T) (S.smul_mem _ h1))
  have e11 : single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ∈ S := by
    have h : single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) = 1 - single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [h]
    exact S.sub_mem h1 e00
  rw [eq_top_iff]
  intro M _
  rw [matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have h : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [h]
  apply S.smul_mem
  fin_cases i <;> fin_cases j
  · exact e00
  · exact e01
  · exact e10
  · exact e11

end Matrices

section Representations

variable {Γ : Type u} [Group Γ]

/-- The character of a matrix representation is the trace of its matrices. -/
theorem character_matrixObject {n : ℕ} (ρ : Γ →* GL (Fin n) ℂ) (g : Γ) :
    (matrixObject ρ).representation.character g = trace (ρ g).val :=
  Matrix.trace_toLin'_eq _

/-- A matrix representation of positive degree is irreducible when every subspace
stable under its matrices is `⊥` or `⊤`. -/
theorem isIrreducible_of_submodule {k : ℕ} (hk : 0 < k) (τ : Γ →* GL (Fin k) ℂ)
    (h : ∀ U : Submodule ℂ (Fin k → ℂ), (∀ g, ∀ v ∈ U, (τ g).val *ᵥ v ∈ U) →
      U = ⊥ ∨ U = ⊤) :
    (matrixObject τ).IsIrreducible := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hI : Representation.IsIrreducible (Langlands.LinearAlgebra.matrixAction τ) := by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun hb => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
    · obtain ⟨x, hx⟩ := exists_ne (0 : Fin k → ℂ)
      have hmem : x ∈ (⊤ : Subrepresentation (Langlands.LinearAlgebra.matrixAction τ)).toSubmodule :=
        Submodule.mem_top
      rw [← hb] at hmem
      exact hx ((Submodule.mem_bot ℂ).mp hmem)
    · rcases h U.toSubmodule (fun g v hv => U.apply_mem_toSubmodule g hv) with hU | hU
      · exact Or.inl (Subrepresentation.toSubmodule_injective hU)
      · exact Or.inr (Subrepresentation.toSubmodule_injective hU)
  exact hI

/-- A matrix representation of positive degree whose matrices span all matrices is
irreducible. -/
theorem isIrreducible_of_span {k : ℕ} (hk : 0 < k) (τ : Γ →* GL (Fin k) ℂ)
    (hspan : Submodule.span ℂ (Set.range fun g => (τ g).val) = ⊤) :
    (matrixObject τ).IsIrreducible := by
  refine isIrreducible_of_submodule hk τ fun U hU => ?_
  -- Every matrix preserves `U`.
  have key (M : Matrix (Fin k) (Fin k) ℂ) : ∀ x ∈ U, M *ᵥ x ∈ U := by
    let K : Submodule ℂ (Matrix (Fin k) (Fin k) ℂ) :=
      { carrier := {M | ∀ x ∈ U, M *ᵥ x ∈ U}
        add_mem' := by
          intro M M' hM hM' x hx
          rw [add_mulVec]
          exact U.add_mem (hM x hx) (hM' x hx)
        zero_mem' := by
          intro x _
          rw [zero_mulVec]
          exact U.zero_mem
        smul_mem' := by
          intro c M hM x hx
          rw [smul_mulVec]
          exact U.smul_mem c (hM x hx) }
    have hle : Submodule.span ℂ (Set.range fun g => (τ g).val) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩ x hx
      exact hU g x hx
    rw [hspan] at hle
    exact hle (Submodule.mem_top (x := M))
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  · right
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    rw [eq_top_iff]
    intro y _
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc
      apply hx0
      funext j
      by_contra hj
      exact hc ⟨j, hj⟩
    let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b => if b = i then y a * (x i)⁻¹ else 0
    have hM : M *ᵥ x = y := by
      ext a
      simp [M, mulVec, dotProduct, ite_mul, hi]
    rw [← hM]
    exact key M x hxU

/-- The conjugate dual `g ↦ ((ρ (D.c g))⁻¹)ᵀ` of a matrix representation. -/
def conjugateDual (D : ConjugationData Γ) {n : ℕ} (ρ : Γ →* GL (Fin n) ℂ) :
    Γ →* GL (Fin n) ℂ where
  toFun g := ⟨((ρ (D.c g))⁻¹).valᵀ, (ρ (D.c g)).valᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := by
    apply Units.ext
    simp
  map_mul' g h := by
    apply Units.ext
    simp only [map_mul, _root_.mul_inv_rev, Units.val_mul, transpose_mul]

/-- An irreducible matrix representation whose trace is invariant under `g ↦ (D.c g)⁻¹`
has a parity. -/
theorem exists_hasParity {D : ConjugationData Γ} {n : ℕ} {ρ : Γ →* GL (Fin n) ℂ}
    (hi : (matrixObject ρ).IsIrreducible)
    (ht : ∀ g, trace (ρ g).val = trace (ρ (D.c g)⁻¹).val) : ∃ ε, HasParity D ρ ε := by
  have hchar : (matrixObject ρ).representation.character =
      (matrixObject (conjugateDual D ρ)).representation.character := by
    funext g
    rw [character_matrixObject, character_matrixObject, ht g]
    change _ = trace (((ρ (D.c g))⁻¹).valᵀ)
    rw [trace_transpose, map_inv]
  obtain ⟨f⟩ := FiniteRepresentation.irreducibleCharacterComparison (matrixObject ρ)
    (matrixObject (conjugateDual D ρ)) hi rfl hchar
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := f.toLinearEquiv
  have hl : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    ext x
    simp
  have hr : LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    ext x
    simp
  let P : GL (Fin n) ℂ := ⟨_, _, hl, hr⟩
  have hP (g : Γ) : P.val * (ρ g).val = (conjugateDual D ρ g).val * P.val := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    change (LinearMap.toMatrix' e.toLinearMap).toLin' * _ = _ * (LinearMap.toMatrix' e.toLinearMap).toLin'
    rw [Matrix.toLin'_toMatrix']
    exact f.toIntertwiningMap.isIntertwining' g
  have hinv (g : Γ) : ((ρ (D.c g)).val)ᵀ * P.val * (ρ g).val = P.val := by
    rw [mul_assoc, hP g]
    change (ρ (D.c g)).valᵀ * (((ρ (D.c g))⁻¹).valᵀ * P.val) = P.val
    rw [← mul_assoc, ← transpose_mul, Units.inv_mul, transpose_one, one_mul]
  obtain ⟨ε, hε, -, -⟩ := invariantGramParity Γ D n ρ hi P hinv
  exact ⟨ε, hε⟩

end Representations

section Core

variable {H : Type u} [Group H]

/-- The parity of the base of `φ₀ ⊠ S₂` on a product `H × SL₂(ℂ)` whose conjugation data
acts trivially on the factor `SL₂(ℂ)`. -/
theorem hasParity_base (D : ConjugationData (H × SL₂))
    (hc : ∀ g, D.c g = ((D.c (g.1, 1)).1, g.2)) (hd : D.d.2 = 1)
    {e N : ℕ} (he : 0 < e) (ρ : H × SL₂ →* GL (Fin e) ℂ) (σ : H × SL₂ →* GL (Fin 2) ℂ)
    (A : H × SL₂ →* GL (Fin N) ℂ)
    (hσ : ∀ g, (σ g).val = (g.2 : Matrix (Fin 2) (Fin 2) ℂ))
    (htemp : ∀ a : SL₂, ρ (1, a) = 1)
    (hirr : ∀ U : Submodule ℂ (Fin e → ℂ), (∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (htr : ∀ g, trace (A g).val = trace (ρ g).val * trace (σ g).val)
    {ε : ℂ} (hA : HasParity D A ε) : HasParity D ρ (-ε) := by
  -- `ρ` only depends on the first coordinate.
  have hρ1 (g : H × SL₂) : ρ g = ρ (g.1, 1) := by
    have hg : ρ g = ρ (g.1, 1) * ρ (1, g.2) := by
      rw [← map_mul]
      congr 1
      ext <;> simp
    rw [hg, htemp, mul_one]
  have hσ1 (h : H) : trace (σ (h, 1)).val = 2 := by
    rw [hσ]
    simp
  -- Irreducibility of `ρ`.
  have hρirr : (matrixObject ρ).IsIrreducible := isIrreducible_of_submodule he ρ hirr
  -- The trace of `A` is invariant under `g ↦ (D.c g)⁻¹`.
  obtain ⟨_, B, hB, -⟩ := id hA
  obtain ⟨P, hP⟩ := (conjugateDualityPairing _ D N A).mpr ⟨B, hB⟩
  have htrA (g : H × SL₂) : trace (A g).val = trace (A (D.c g)⁻¹).val := by
    have h1 : (A g).val = (P⁻¹).val * (((A (D.c g))⁻¹).valᵀ * P.val) := by
      rw [← hP g, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1, ← mul_assoc, trace_units_conj', trace_transpose, map_inv]
  -- Hence so is the trace of `ρ`.
  have htrρ (g : H × SL₂) : trace (ρ g).val = trace (ρ (D.c g)⁻¹).val := by
    have hcg : (D.c g)⁻¹ = (((D.c (g.1, 1)).1)⁻¹, (g.2)⁻¹) := by
      rw [hc g]
      rfl
    have hc1 : (D.c (g.1, 1))⁻¹ = (((D.c (g.1, 1)).1)⁻¹, 1) := by
      rw [hc (g.1, 1)]
      simp
    have h2 := htrA (g.1, 1)
    rw [htr, htr, hc1, hσ1, hσ1] at h2
    have h3 : trace (ρ (g.1, 1)).val = trace (ρ ((D.c (g.1, 1)).1⁻¹, 1)).val :=
      mul_right_cancel₀ two_ne_zero h2
    rw [hρ1 g, hρ1 ((D.c g)⁻¹), hcg]
    exact h3
  obtain ⟨ε₀, h₀⟩ := exists_hasParity hρirr htrρ
  -- The standard representation of the last factor is symplectic.
  have hσpar : HasParity D σ (-1) := by
    have form (x y : Fin 2 → ℂ) :
        planeAlternatingForm x y = x 0 * y 1 - x 1 * y 0 := by
      simp [planeAlternatingForm, toBilin'_apply, Fin.sum_univ_two, sub_eq_add_neg]
    refine ⟨Or.inr rfl, planeAlternatingForm, ⟨?_, ?_⟩, ?_⟩
    · exact LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
        (by simp [det_fin_two])
    · intro g x y
      have hcσ : (σ (D.c g)).val = (σ g).val := by
        rw [hσ, hσ, hc g]
      rw [hcσ, hσ]
      calc
        _ = (g.2 : Matrix (Fin 2) (Fin 2) ℂ).det * planeAlternatingForm x y := by
          simp only [form, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
          ring
        _ = _ := by rw [g.2.prop, one_mul]
    · intro x y
      have hdσ : (σ D.d).val = 1 := by
        rw [hσ, hd]
        rfl
      rw [hdσ, one_mulVec, form, form]
      ring
  -- The tensor product `T = ρ ⊗ σ`.
  let T : H × SL₂ →* GL (Fin (e * 2)) ℂ := tensorGL.comp (ρ.prod σ)
  have hT : HasParity D T (ε₀ * -1) := h₀.tensor hσpar parityMatrix
  have hTval (g : H × SL₂) : (T g).val = tensorMatrix (ρ g).val (σ g).val := rfl
  -- `T` is irreducible.
  have hspanρ : Submodule.span ℂ (Set.range fun g => (ρ g).val) = ⊤ := by
    have : Representation.IsIrreducible (Langlands.LinearAlgebra.matrixAction ρ) := hρirr
    exact Langlands.LinearAlgebra.matrix_span_eq_top_of_irreducible ρ
  have hspanT : Submodule.span ℂ (Set.range fun g => (T g).val) = ⊤ := by
    rw [eq_top_iff, ← span_tensorMatrix hspanρ span_SL₂]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    refine ⟨(g.1, a), ?_⟩
    change tensorMatrix (ρ (g.1, a)).val (σ (g.1, a)).val = tensorMatrix (ρ g).val a.val
    rw [hρ1 (g.1, a), hρ1 g, hσ]
  have hTirr : (matrixObject T).IsIrreducible :=
    isIrreducible_of_span (Nat.mul_pos he two_pos) T hspanT
  -- `T` and `A` have the same character, hence are equivalent.
  have hrank : e * 2 = N := by
    have h := htr 1
    simp only [map_one, Units.val_one, trace_one, Fintype.card_fin] at h
    exact_mod_cast h.symm
  have hchar : (matrixObject T).representation.character =
      (matrixObject A).representation.character := by
    funext g
    rw [character_matrixObject, character_matrixObject, hTval, trace_tensorMatrix, htr]
  obtain ⟨f⟩ := FiniteRepresentation.irreducibleCharacterComparison (matrixObject T)
    (matrixObject A) hTirr (by
      change Module.finrank ℂ (Fin (e * 2) → ℂ) = Module.finrank ℂ (Fin N → ℂ)
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, hrank]) hchar
  have hTε : HasParity D T ε := HasParity.pull f hA
  have hε := HasParity.unique hTirr hT hTε
  have hε₀ : ε₀ = -ε := by
    rw [← hε]
    ring
  rw [← hε₀]
  exact h₀

end Core

end ShapeParity

open ShapeParity

/-- `ShapeParityStatement`: if a block of shape `φ₀ ⊠ S₂` is conjugate-self-dual of parity
`ε`, then `swapRep φ₀` is conjugate-self-dual of parity `-ε`. -/
theorem shapeParity : ShapeParityStatement.{u} := by
  intro p _ F E lift N A ε hA hS
  cases lift with
  | none =>
    have h : HasParity (ConjugationData.untwisted _) hS.base.val (-ε) :=
      hasParity_base (H := LSource nonarchimedean (weilSubgroup F E)) _ (fun _ => rfl) rfl
        hS.pos hS.base.val (Classification.Index.planeRep (weilSubgroup F E) true).val A.val
        (fun _ => rfl) hS.tempered hS.irreducible
        (fun ⟨⟨w, b⟩, c⟩ => hS.trace w b c) hA
    obtain ⟨hη, B, ⟨hB, hi⟩, ht⟩ := h
    refine ⟨hη, B, ⟨hB, ?_⟩, ht⟩
    rintro ⟨⟨w, d⟩, a⟩ x y
    exact hi ((w, a), d) x y
  | some q =>
    exact q.swap_hasParity hS.base
      (hasParity_base (H := LSource nonarchimedean (weilSubgroup F E)) q.aData (fun _ => rfl)
        rfl hS.pos hS.base.val (Classification.Index.planeRep (weilSubgroup F E) true).val
        A.val (fun _ => rfl) hS.tempered hS.irreducible
        (fun ⟨⟨w, b⟩, c⟩ => hS.trace w b c) hA)

end Langlands.Endoscopy.CoTempered
