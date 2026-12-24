import Langlands.Endoscopy.Weighted.ClassDescentProof
import Langlands.Endoscopy.Weighted.RowIdentification

/-! # Assembly of group-class fibres with twist-dependent centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open scoped Classical

universe u v w t e l s a b i j k z a' b' i' j' k'

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LieDescentRow
variable {Λ R : Type*} [Fintype Λ] (W : Λ → LieDescentRow.{t,a,b,i,j,k} F)

/-- The contribution of one twist before averaging, with each Lie class
assigned to its original rational group class. -/
def Fibres (J : R → ℂ) : Prop :=
  letI : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
  ∃ f : ∀ L, (W L).D.C → R, ∀ r, J r = ∑ L, ∑ c, if f L c = r then (W L).term c else 0

variable {W} {Λ' : Type*} [Fintype Λ'] {W' : Λ' → LieDescentRow.{t,a',b',i',j',k'} F}
  {J : R → ℂ}

theorem Fibres.reindex (h : Fibres W J) (a₀ : Λ' ≃ Λ)
    (T : ∀ L, Identification (W (a₀ L)) (W' L)) : Fibres W' J := by
  let : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
  let : ∀ L, Fintype (W' L).D.C := fun _ => Fintype.ofFinite _
  obtain ⟨f, hf⟩ := h
  refine ⟨fun L c => f (a₀ L) ((T L).classes.symm c), fun r => ?_⟩
  rw [hf]
  symm
  refine Fintype.sum_equiv a₀ _ _ fun L => ?_
  symm
  refine Fintype.sum_equiv (T L).classes _ _ fun c => ?_
  simp only [Equiv.symm_apply_apply, (T L).term_eq]

end LieDescentRow

namespace Unramified
variable {n : ℕ} {ι : Fin n → Type s} [∀ y, Fintype (ι y)]
  {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular} {Λ : Type z} [Fintype Λ]
  {D : SurvivingClasses P j ι} {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}

namespace SurvivingClasses
variable (D : SurvivingClasses P j ι)

def classContribution (y : Fin n) (r : P.Rep j) : ℂ :=
  ∑ x : ι y, if D.label ⟨y,x⟩ = r then
    (D.index ⟨y,x⟩ : ℂ) * P.transferTerm j (D.label ⟨y,x⟩) else 0

theorem average_classContribution (h : P.Comparison) (r : P.Rep j) :
    P.transferTerm j r = (n : ℂ)⁻¹ * ∑ y, D.classContribution y r := by
  rw [D.fibre h r, Fintype.sum_sigma]
  rfl

/-- After transporting each twist to common rows, keep all the original
class labels in the average. -/
theorem groups_of_fibres (h : P.Comparison)
    (hf : ∀ y, LieDescentRow.Fibres W (D.classContribution y)) :
    LieDescentRow.Groups W (P.transferTerm j) := by
  let : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
  choose f he using hf
  refine ⟨n, D.pos, fun L y => f y L, fun r => ?_⟩
  rw [D.average_classContribution h r, Finset.sum_comm]
  simp_rw [he]

/-- When the multiplier is retained, take the disjoint union of the
separate face sets. The averaging factor is already in the row scalars. -/
theorem groups_sigma (h : P.Comparison) {I : Fin n → Type z} [∀ y, Fintype (I y)]
    (V : ∀ y, I y → LieDescentRow.{t,a,b,i,j,k} F)
    (hf : ∀ y, LieDescentRow.Fibres (V y) (fun r => (n : ℂ)⁻¹ * D.classContribution y r)) :
    LieDescentRow.Groups (fun p : Σ y, I y => V p.1 p.2) (P.transferTerm j) := by
  let : ∀ y L, Fintype (V y L).D.C := fun _ _ => Fintype.ofFinite _
  choose f he using hf
  refine ⟨1, one_pos, fun p _ => f p.1 p.2, fun r => ?_⟩
  rw [D.average_classContribution h r, Finset.mul_sum, Nat.cast_one, inv_one, one_mul, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  simpa only [Fin.sum_univ_one] using he y r

end SurvivingClasses

namespace ClassDescent
variable (C : ClassDescent D W) (y : Fin n)

/-- Only the integrals belonging to this twist are evaluated in this
ambient centralizer. -/
def IntegralAt : Prop :=
  ∀ x, C.integral ⟨y, x⟩ =
    ∑ c, (↑(C.ω ((C.A y).transporter x c)) : ℂ) * ∑ L,
      (W L).scalar * (W L).D.term (W L).m (C.classes y L ⟨x, c⟩)

def FactorAt : Prop :=
  ∀ x c L, C.factor ⟨y, x⟩ * (↑(C.ω ((C.A y).transporter x c)) : ℂ) =
    (C.κ y : ℂ) * (W L).factor (C.classes y L ⟨x, c⟩)

variable (hJ : C.IntegralAt y) (hΔ : C.FactorAt y)
include hJ hΔ

theorem refined_at (x : ι y) :
    (D.index ⟨y,x⟩ : ℂ) * P.transferTerm j (D.label ⟨y,x⟩) =
      ∑ L, ∑ c, (C.κ y : ℂ) * (W L).term (C.classes y L ⟨x,c⟩) := by
  rw [C.component, hJ x, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hΔ x c L, LieDescentRow.term]
  ring

theorem contribution_eq (r : P.Rep j) :
    letI : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
    D.classContribution y r = ∑ L, ∑ c : (W L).D.C,
      if C.toLabel y L c = r then (C.κ y : ℂ) * (W L).term c else 0 := by
  let : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
  unfold SurvivingClasses.classContribution
  trans ∑ L, ∑ p : Σ x, (C.A y).orbit x,
    if D.label ⟨y,p.1⟩ = r then (C.κ y : ℂ) * (W L).term (C.classes y L p) else 0
  · simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact C.refined_at y hJ hΔ x
    · simp
  · refine Finset.sum_congr rfl fun L _ => ?_
    refine Fintype.sum_equiv (C.classes y L) _ _ fun p => ?_
    rw [C.toLabel_classes]

theorem fibres (hκ : C.κ y = 1) : LieDescentRow.Fibres W (D.classContribution y) := by
  refine ⟨C.toLabel y, fun r => ?_⟩
  simpa only [hκ, Units.val_one, one_mul] using C.contribution_eq y hJ hΔ r

theorem scaled_fibres : LieDescentRow.Fibres (fun L => C.scaled (y,L))
    (fun r => (n : ℂ)⁻¹ * D.classContribution y r) := by
  refine ⟨C.toLabel y, fun r => ?_⟩
  dsimp only [scaled]
  rw [C.contribution_eq y hJ hΔ r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · simp only [LieDescentRow.term]
    ring
  · exact mul_zero _

end ClassDescent
end Unramified
end Langlands.Endoscopy.Weighted
