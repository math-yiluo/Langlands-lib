import Langlands.Endoscopy.Real.ProductCMFactors
import Langlands.Group.GL.RankMaps

/-! # The block diagonal standard map and the finite sum -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Global Parameter GeneralLinear

universe u
variable {Γ : Type u} [Group Γ] {m n : ℕ}

/-- The standard block map on the ambient general linear groups, retaining
    the source coordinate and applying the embedding character on the right. -/
def standardMap (m n : ℕ) (η : Γ →* ℂˣ) :
    (ComplexGL m × ComplexGL n) × Γ →* ComplexGL (m + n) × Γ where
  toFun t := (blockSum (t.1.1, scalar (η t.2) * t.1.2), t.2)
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, map_one, one_mul]
    exact Prod.ext (map_one blockSum) rfl
  map_mul' x y := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [(show Commute (scalar (η y.2)) x.1.2 from Matrix.GeneralLinearGroup.scalar_commute _ _).mul_mul_mul_comm]
    rw [← map_mul]
    rfl

theorem standardMap_blocks (η : Γ →* ℂˣ) (g : ComplexGL m) (h : ComplexGL n) (t : Γ) :
    (standardMap m n η ((g,h),t)).1.val.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks g.val 0 0 (scalar (η t) * h).val := by
  ext i j
  cases i <;> cases j <;> simp [standardMap]

theorem standardMap_injective (η : Γ →* ℂˣ) : Function.Injective (standardMap m n η) := by
  rintro ⟨⟨g,h⟩,t⟩ ⟨⟨g',h'⟩,t'⟩ he
  have ht : t = t' := congrArg Prod.snd he
  subst t'
  have hm := congrArg (fun z : ComplexGL (m+n) × Γ =>
    z.1.val.submatrix finSumFinEquiv finSumFinEquiv) he
  rw [standardMap_blocks, standardMap_blocks] at hm
  refine Prod.ext (Prod.ext (Units.ext ?_) (mul_left_cancel (a := scalar (η t)) (Units.ext ?_))) rfl
  · exact congrArg Matrix.toBlocks₁₁ hm
  · exact congrArg Matrix.toBlocks₂₂ hm

theorem continuous_standardMap [TopologicalSpace Γ] (η : Γ →* ℂˣ) (hη : Continuous η) :
    Continuous (standardMap m n η) := by
  have hc : Continuous (fun t : (ComplexGL m × ComplexGL n) × Γ =>
      (scalar (η t.2) : ComplexGL n) * t.1.2) :=
    (scalarContinuous.continuous.comp (hη.comp continuous_snd)).mul continuous_fst.snd
  exact (blockSumContinuous.continuous.comp (continuous_fst.fst.prodMk hc)).prodMk continuous_snd

namespace CM

variable {K : Type u} [Field K] [NumberField K] {v : FinitePlace K} {s : Shape}

/-- Coordinates in the order of the original family of rows. -/
abbrev RowIndex (s : Shape) := Σ i : s.I, Fin (s.rank i)

/-- Undo the separation into symplectic and orthogonal rows. -/
def joinIndex (s : Shape) : SIndex s ⊕ OIndex s ≃ RowIndex s :=
  let f := Equiv.sumCompl (fun i => s.kind i = .symplectic)
  (Equiv.sumSigmaDistrib (fun i => Fin (s.rank (f i)))).symm.trans
    (Equiv.sigmaCongrLeft (β := fun i => Fin (s.rank i)) f)

def rowOrder (r : Fin m ≃ SIndex s) (q : Fin n ≃ OIndex s) :
    Fin (m+n) ≃ RowIndex s :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr r q).trans (joinIndex s))

theorem standardMap_diagonal (e : RecAt v) (η : Quasi v)
    (α : Fin m → Quasi v) (β : Fin n → Quasi v) (w : WeilAt v) (d : SL₂) :
    (standardMap m n (onSource e η)
      (((diagonalRep e α).val (w,d), (diagonalRep e β).val (w,d)), (w,d))).1.val =
      Matrix.diagonal ((Sum.elim (fun i => (α i (artin v e w) : ℂ))
        (fun j => ((η * β j) (artin v e w) : ℂ))) ∘ finSumFinEquiv.symm) := by
  apply Matrix.submatrix_equiv_eq_diagonal_iff.mp
  rw [standardMap_blocks, diagonalRep_apply, Units.val_mul, diagonalRep_apply]
  change Matrix.fromBlocks _ _ _ ((Matrix.diagonal fun _ => (η (artin v e w) : ℂ)) * _) = _
  rw [Matrix.diagonal_mul_diagonal, Matrix.fromBlocks_diagonal]
  rfl

namespace Family

variable (F : Family K (Negative s))
  {χ : ∀ i : Orthogonal s, HeckeCharacter (F.planes.ext i).E}
  (P : ∀ i, (F.planes.ext i).LocalPair v (χ i)) (a : Symplectic s → ℂˣ)
  (e : RecAt v) (r : Fin m ≃ SIndex s) (q : Fin n ≃ OIndex s)

theorem transfer (η : Quasi v) (β : OIndex s → Quasi v)
    (h : ∀ j, η * β j = F.oChar P a j) (t : LSource .nonarchimedean (WeilAt v)) :
    (standardMap m n (onSource e η)
      (((diagonalRep e (F.sChar P a ∘ r)).val t, (diagonalRep e (β ∘ q)).val t), t)).1.val =
      (Matrix.blockDiagonal' (fun i => ((diagonalRep e (F.coordinates P a i)).val t).val)).submatrix
        (rowOrder r q) (rowOrder r q) := by
  obtain ⟨w,d⟩ := t
  rw [standardMap_diagonal]
  have hb := Matrix.blockDiagonal'_diagonal (fun (i : s.I) (j : Fin (s.rank i)) =>
    (F.coordinates P a i j (artin v e w) : ℂ))
  change _ = (Matrix.blockDiagonal' (fun i : s.I => Matrix.diagonal
    (fun j => (F.coordinates P a i j (artin v e w) : ℂ)))).submatrix (rowOrder r q) (rowOrder r q)
  rw [hb, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext k
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective k
  have he : rowOrder r q (finSumFinEquiv j) = joinIndex s ((Equiv.sumCongr r q) j) :=
    congrArg ((Equiv.sumCongr r q).trans (joinIndex s)) (finSumFinEquiv.symm_apply_apply j)
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  refine Eq.trans ?_ (congrArg (fun u : RowIndex s =>
    (F.coordinates P a u.1 u.2 (artin v e w) : ℂ)) he.symm)
  cases j with
  | inl i => rfl
  | inr j => simp only [Sum.elim_inr, h]; rfl

end Family
end CM
end Langlands.Endoscopy.Real.ProductGlobalization
