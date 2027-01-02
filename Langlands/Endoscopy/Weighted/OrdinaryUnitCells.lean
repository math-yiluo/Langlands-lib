import Langlands.Endoscopy.Weighted.OrdinaryCompactLevels
import Langlands.Endoscopy.Weighted.PairedMeasuredBranch
import Langlands.Endoscopy.Weighted.CellDiscriminantOrder

/-! # Counting ordinary labels at unit places -/

noncomputable section
universe u v w a b c
open MeasureTheory Filter
open scoped ValuativeRel Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalField

namespace HeightBlock.ChamberCells
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{u,v,w} a} (A : B.ChamberCells R)

/-- Integrate the density on all cells, including those on which it vanishes. -/
theorem mass_sum : B.mass = ∑ c, ∑ j, A.mass c j := by
  unfold HeightBlock.mass
  refine Finset.sum_congr rfl fun c _ => ?_
  have he (i : A.I c) : Set.EqOn (B.f c) (fun _ => B.f c (A.sample c i)) (A.region c i) :=
    fun t ht => A.density c i t ht
  have hi (i : A.I c) : IntegrableOn (B.f c) (A.region c i) (B.ν c) :=
    (integrableOn_const (A.volume c i)).congr_fun (he i).symm (A.measurable c i)
  have hz (t : B.X c) (ht : t ∉ ⋃ i, A.region c i) : B.f c t = 0 :=
    Classical.byContradiction fun hn => ht (Set.mem_iUnion.mpr (A.cover c t hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_iUnion_fintype (A.measurable c) (A.disjoint c) hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (A.measurable c i) (he i), setIntegral_const, Complex.real_smul]
  rfl

namespace Labels
variable {A} (D : A.Labels)

/-- All compact labels, retaining their class and cell. -/
abbrev Total := Σ p : Σ c, A.I c, D.X p.1 p.2

theorem total_mass (h : ∀ c, D.coeff c = 1) :
    B.mass = (Nat.card D.Total : ℂ) * D.factor := by
  rw [A.mass_sum, Total, Nat.card_sigma, Nat.cast_sum, Fintype.sum_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [D.mass, h, one_mul]

theorem unique_cells (h : ∀ c, D.coeff c = 1) (hd : D.factor = 1) (hm : B.mass = 1) :
    Nat.card D.Total = 1 ∧ Nat.card (Σ c, A.I c) = 1 := by
  rw [D.total_mass h, hd, Complex.ofReal_one, mul_one] at hm
  have ht : Nat.card D.Total = 1 := by exact_mod_cast hm
  obtain ⟨hs, hn⟩ := Nat.card_eq_one_iff_unique.mp ht
  refine ⟨ht, Nat.card_eq_one_iff_unique.mpr ⟨?_, hn.map Sigma.fst⟩⟩
  constructor
  intro x y
  obtain ⟨i⟩ := D.nonempty x.1 x.2
  obtain ⟨j⟩ := D.nonempty y.1 y.2
  exact congrArg Sigma.fst (hs.elim (⟨x,i⟩ : D.Total) ⟨y,j⟩)

end Labels
end HeightBlock.ChamberCells

namespace OrdinaryPlace
section Local
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : OrdinaryPlace.{u,v,w,a,b,c} F)

/-- Finiteness of the entire local orbit index. -/
theorem finite_cell : Finite P.cell := by
  let := (P.U.orbit P.b).finite
  let := P.U.finite_integralCosets P.b
  exact inferInstanceAs (Finite (Σ c, P.U.IntegralCosets P.b c))

/-- At a unit of the full root product, there is one cell and one label. -/
theorem card_one (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card P.D.datum.weylGroup) (h : P.U.Normalized)
    (he : InvariantFrame P.ρ P.e) (hl : IsLevi P.D P.ρ P.S) (hb : P.b.Integral)
    (hu : ∀ i, algebraicExtensionAddValuation F (SeparableClosure F)
      (P.X (P.D.datum.root i)) = 0) :
    Nat.card (Σ z : P.cell, P.labels h.standard z) = 1 ∧ Nat.card P.cell = 1 := by
  let L := P.U.localLabels P.b 1 h.standard
  have hm := P.U.mass_one_of_levi_units p hw h he hl P.chart.hx hb (fun i _ => hu i)
  have hv : algebraicExtensionAddValuation F (SeparableClosure F) P.X.rootProduct = 0 := by
    unfold ToralPoint.rootProduct
    apply Finset.prod_induction _ (fun y => algebraicExtensionAddValuation F (SeparableClosure F) y = 0)
    · intro x y hx hy
      rw [AddValuation.map_mul, hx, hy, zero_add]
    · exact AddValuation.map_one _
    · exact fun i _ => hu i
  have hd : L.factor = 1 := by
    have ht := P.U.halfDensity_sq_mul_pow P.chart.hx (n := 0) (by simpa using hv)
    rw [pow_zero, mul_one] at ht
    change L.factor ^ 2 = 1 at ht
    nlinarith [L.pos]
  exact L.unique_cells (fun _ => rfl) hd hm

end Local

private theorem finite_product {V : Type*} (I : V → Type*) (hf : ∀ i, Finite (I i))
    (hu : ∀ᶠ i in cofinite, Nat.card (I i) = 1) : Finite (∀ i, I i) := by
  let Z := (eventually_cofinite.mp hu).toFinset
  refine Finite.of_injective (fun f : ∀ i, I i => fun i : Z => f i.val) ?_
  intro f g e
  funext i
  by_cases hi : Nat.card (I i) = 1
  · exact (Nat.card_eq_one_iff_unique.mp hi).1.elim _ _
  · exact congrFun e ⟨i, (eventually_cofinite.mp hu).mem_toFinset.mpr hi⟩

open LangSubgroup LangSubgroup.IndexedOrbits
variable {V : Type u} {F : V → Type u} [∀ i, Field (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, IsNonarchimedeanLocalField (F i)]
  (P : ∀ i, OrdinaryPlace.{u,v,w,a,b,c} (F i)) (n : V → ℕ)

/-- Finiteness passes through restriction and matching for every twist. -/
theorem finite_index (hu : ∀ᶠ i in cofinite, Nat.card (P i).cell = 1)
    (A : FrobeniusCentralizer (family (cyclic P n)).center)
    (j : (family (cyclic P n)).center) : Finite ((family (cyclic P n)).Index A j) := by
  let := finite_product (fun i => (P i).cell) (fun i => (P i).finite_cell) hu
  exact Finite.of_injective (fun c : (family (cyclic P n)).Index A j =>
    (show ∀ i, (P i).cell from c.val.val)) (fun _ _ h => Subtype.ext (Subtype.ext h))

theorem finite_index_of_units (p : ℕ) [Fact p.Prime] [∀ i, CharP (F i) p]
    (hw : ∀ i, ¬ p ∣ Nat.card (P i).D.datum.weylGroup) (h : ∀ i, (P i).U.Normalized)
    (he : ∀ i, InvariantFrame (P i).ρ (P i).e) (hl : ∀ i, IsLevi (P i).D (P i).ρ (P i).S)
    (hb : ∀ᶠ i in cofinite, (P i).b.Integral)
    (hu : ∀ᶠ i in cofinite, ∀ j, algebraicExtensionAddValuation (F i) (SeparableClosure (F i))
      ((P i).X ((P i).D.datum.root j)) = 0)
    (A : FrobeniusCentralizer (family (cyclic P n)).center)
    (j : (family (cyclic P n)).center) : Finite ((family (cyclic P n)).Index A j) :=
  finite_index P n ((hb.and hu).mono fun i hi =>
    ((P i).card_one p (hw i) (h i) (he i) (hl i) hi.1 hi.2).2) A j

end OrdinaryPlace
end Langlands.Endoscopy.Weighted
