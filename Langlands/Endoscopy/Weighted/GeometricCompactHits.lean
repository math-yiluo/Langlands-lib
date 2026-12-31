import Langlands.Endoscopy.Weighted.GeometricDegreeCut
import Langlands.Endoscopy.Weighted.CentralizerHitTrace

/-! # Local compact labels on adelic degree hits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily.DegreeCut
open _root_.CategoryTheory GMFamily FrobeniusCentralizer
universe u t w r s v z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  {S : ∀ i, LangSubgroup (G i)} {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  {R : OrbitFamily S J I} {A : FrobeniusCentralizer R.center} {Λ : Type w}
  (D : R.DegreeCut A Λ) (j : R.center) (K : ∀ i, Subgroup (J i)) (Z : Finset V)
  (H : Levels R A j K Z) (hk : R.productLevel K ≤ A.fixed)
  (hcl : (A.principal ⊓ A.fixed ⊔ R.productLevel K).relIndex A.fixed ≠ 0)
  (hu : Nat.card ↥(A.principal ⊓ R.productLevel K) ≠ 0) [Finite A.coinvariantMap.ker]

/-- At each matching tuple and accepted degree, take one compact label at
each of the places of `Z`. -/
abbrev CompactHits := Σ p : (D.truncation j).Index, R.LevelLabels K p.1.val Z

/-- Removing the redundant restriction to the group of lifts and then
projecting to the finite set of places. -/
def compactEquiv : (D.table j K Z H hk hcl hu).CompactPoints ≃ D.CompactHits j K Z := by
  apply Equiv.sigmaCongrRight
  intro p
  refine Equiv.trans ?_ (R.levelEquiv K p.1.val Z (H.outside p.1)).toEquiv
  refine Quotient.congr (Subgroup.subgroupOfEquivOfLe (hk.trans A.fixed_le)).toEquiv ?_
  intro x y
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
  change (x.val.val⁻¹ * y.val.val ∈ R.stabilizer p.1.val) ↔
    (x.val.val⁻¹ * y.val.val ∈ R.stabilizer p.1.val)
  exact Iff.rfl

/-- Counting the table by a sum over matched orbits and a product of local
stabilizer indices. -/
theorem table_card [Fintype (R.Index A j)] [∀ i, Fintype ↥((D.truncation j).hits i)] :
    (D.table j K Z H hk hcl hu).fibres.card =
    (A.quotient (R.productLevel K) hk hcl hu).factor *
      ∑ c : R.Index A j, (Nat.card ↥(D.hits c.val) : ℂ) *
        ↑(∏ i ∈ Z, (R.level i (c.val.val i)).relIndex (K i)) := by
  rw [table, Cosets.Truncation.table_card]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [← R.stabilizer_index K c.val Z (H.outside c)]
  rfl

section Lift
variable {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {Φ : Finset E} {B : HeightBlock.{r,s,v} a} {U : B.ChamberCells Φ}
  {M : Type z} [AddCommGroup M] {χ : AddChar M ℂ} {d : ℝ} (C : U.ClassLabels χ d)
  (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(a ⊓ Lᗮ))
  (q : ℕ) (ξ : ↥(a ⊓ Lᗮ)) (n : ℕ) (l : M) [Finite (D.truncation j).Index]

/-- A uniform projection from chamber labels to the product of local labels
supplies the orbit comparison for the chamber trace. -/
def lifted (f : C.LabelledHits L Q Γ ξ l → D.CompactHits j K Z)
    (hf : ∀ y, Nat.card {x // f x = y} = q ^ n) :
    C.LiftedOrbits.{r,s,v,u,max (max t u) w,z} L Q Γ q ξ (A.quotient (R.productLevel K) hk hcl hu) n l where
  X := (D.truncation j).Point
  I := (D.truncation j).Index
  table := D.table j K Z H hk hcl hu
  project x := (D.compactEquiv j K Z H hk hcl hu).symm (f x)
  lifts y := by
    let b := D.compactEquiv j K Z H hk hcl hu
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      show b.symm (f x) = y ↔ f x = b y from b.symm_apply_eq)).trans (hf (b y))

end Lift
end Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily.DegreeCut
