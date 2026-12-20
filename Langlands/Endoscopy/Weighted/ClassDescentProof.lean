import Langlands.Endoscopy.Weighted.ClassDescent

/-!
# Regrouping the refined transfer terms by Lie class: proof

This module proves `Langlands.Endoscopy.Weighted.Unramified.ClassDescentStatement`
(module `Langlands.Endoscopy.Weighted.ClassDescent`), the passage from formula (2) to
formulas (5) and (6) in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §5.4, pp. 153–155.

`ClassDescent.toLabel y L c` is the group class of the pair `(x, c')` that
`ClassDescent.classes y L` attaches to a Lie class `c` of the row `W L`.
`ClassDescent.transferTerm_eq` combines `SurvivingClasses.fibre` with
`ClassDescent.refined_term` and reindexes the inner sums through the equivalences
`ClassDescent.classes`: every transfer term is `n⁻¹` times the sum, over the
surviving twists `y`, the rows `L` and the Lie classes `c` lying over it, of
`κ y` times the Lie term of `c`. `classDescentStatement` reads off both
conclusions of the statement.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified

open scoped Classical

universe u v w t e l s a b i j k z

namespace ClassDescent

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s} [∀ y, Fintype (ι y)]
  {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular} {Λ : Type z} [Fintype Λ]
  {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}
  (C : ClassDescent D W)

/-- The original group class over the Lie class `c` of the row `W L` at the
surviving twist `y`: the label of the class index `x` of the pair `(x, c')`
corresponding to `c` under `C.classes y L`. -/
def toLabel (y : Fin n) (L : Λ) (c : (W L).D.C) : P.Rep j :=
  D.label ⟨y, ((C.classes y L).symm c).1⟩

omit [∀ y, Fintype (ι y)] [Fintype Λ] in
theorem toLabel_classes (y : Fin n) (L : Λ) (p : Σ x, (C.A y).orbit x) :
    C.toLabel y L (C.classes y L p) = D.label ⟨y, p.1⟩ := by
  simp [toLabel]

/-- Formulas (5) and (6) of §5.4 before the choice of rows: each transfer term is
`n⁻¹` times the sum over the twists `y`, the rows `L` and the Lie classes over it
of `κ y` times the Lie term. -/
theorem transferTerm_eq (h : P.Comparison) (hJ : C.IntegralExpansion)
    (hΔ : C.FactorExpansion) (r : P.Rep j) :
    letI : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
    P.transferTerm j r = (n : ℂ)⁻¹ * ∑ y, ∑ L, ∑ c : (W L).D.C,
      if C.toLabel y L c = r then (C.κ y : ℂ) * (W L).term c else 0 := by
  let _ : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
  rw [D.fibre h r, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ x : ι y, (if D.label ⟨y, x⟩ = r then
          (D.index ⟨y, x⟩ : ℂ) * P.transferTerm j (D.label ⟨y, x⟩) else 0)
      = ∑ x : ι y, ∑ L, ∑ c : (C.A y).orbit x,
          if D.label ⟨y, x⟩ = r then (C.κ y : ℂ) * (W L).term (C.classes y L ⟨x, c⟩)
          else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · exact C.refined_term hJ hΔ y x
        · simp
    _ = ∑ L, ∑ p : Σ x, (C.A y).orbit x,
          if D.label ⟨y, p.1⟩ = r then (C.κ y : ℂ) * (W L).term (C.classes y L p)
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Fintype.sum_sigma]
    _ = _ := by
        refine Finset.sum_congr rfl fun L _ => ?_
        refine Fintype.sum_equiv (C.classes y L) _ _ fun p => ?_
        rw [C.toLabel_classes]

end ClassDescent

/-- **Equations (2), (5) and (6) of Waldspurger §5.4** (pp. 153–155): under the
integral and factor expansions, the transfer terms are the fibre sums of the rows
indexed by (twist, Levi) and scaled by `κ y / n`, and of the original rows when
every `κ y = 1`. -/
theorem classDescentStatement : ClassDescentStatement.{u,v,w,t,e,l,s,a,b,i,j,k,z} := by
  intro F _ _ _ _ n ι _ P j Λ _ D W C h hJ hΔ
  let _ : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
  constructor
  · refine ⟨1, one_pos, fun p _ c => C.toLabel p.1 p.2 c, fun r => ?_⟩
    rw [C.transferTerm_eq h hJ hΔ r, Fintype.sum_prod_type, Nat.cast_one, inv_one, one_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Fin.sum_univ_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · simp only [LieDescentRow.term, ClassDescent.scaled]
      ring
    · simp
  · intro hκ
    refine ⟨n, D.pos, fun L s c => C.toLabel s L c, fun r => ?_⟩
    rw [C.transferTerm_eq h hJ hΔ r, Finset.sum_comm]
    simp only [hκ, Units.val_one, one_mul]

end Langlands.Endoscopy.Weighted.Unramified
