import Langlands.Endoscopy.Weighted.LeviCutSpaces

/-! # The finite interval of invariant Levi cuts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M R T : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem LeviDirections.cut (h : LeviDirections σ M) : InvariantCut σ M := h.1

namespace InvariantCut

/-- A sufficiently large integral multiple of the first direction prevents
cancellation at any root where it is nonzero. -/
theorem inter (h : InvariantCut σ R) (k : InvariantCut σ T) : InvariantCut σ (R ∩ T) := by
  obtain ⟨z, hz, hr⟩ := h
  obtain ⟨y, hy, ht⟩ := k
  obtain ⟨m, hm⟩ := (Set.finite_range fun i => |y (D.datum.root i)|).bddAbove
  let n := m + 1
  refine ⟨n • z + y, fun g x => by simp only [LinearMap.add_apply, LinearMap.smul_apply, hz, hy], ?_⟩
  intro i
  have hn : |y (D.datum.root i)| < n := lt_of_le_of_lt (hm ⟨i, rfl⟩) (lt_add_one m)
  rw [Set.mem_inter_iff, hr, ht, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases h0 : z (D.datum.root i) = 0
  · simp [h0]
  · have ha : 1 ≤ |z (D.datum.root i)| := by
      have := abs_pos.mpr h0
      omega
    have hpos : 0 < n := lt_of_le_of_lt (abs_nonneg _) hn
    have hle : n ≤ |n * z (D.datum.root i)| := by
      rw [abs_mul, abs_of_pos hpos]
      simpa using mul_le_mul_of_nonneg_left ha hpos.le
    refine ⟨fun h => (h0 h.1).elim, fun he => ?_⟩
    rw [eq_neg_of_add_eq_zero_left he, abs_neg] at hle
    exact (hn.not_ge hle).elim

/-- A chamber for one Levi and a direction cutting it out yield a regular
invariant direction on all roots, hence chamber data for every invariant cut. -/
theorem directions (h : InvariantCut σ R) (hd : LeviDirections σ M) : LeviDirections σ R := by
  obtain ⟨y, hy, hm⟩ := hd.2
  have k : InvariantCut σ {i | y (D.datum.root i) = 0} := ⟨y, hy, fun _ => Iff.rfl⟩
  obtain ⟨z, hz, hr⟩ := hd.cut.inter k
  refine ⟨h, z, hz, fun i _ he => ?_⟩
  obtain ⟨hi, hi'⟩ := (hr i).mpr he
  exact hm i hi hi'

/-- The rational root sets between a fixed cut and the ambient group.
The cutting direction itself is not part of an index. -/
@[ext] structure Interval (cutBase : InvariantCut σ M) where
  roots : Set D.I
  contains : M ⊆ roots
  cut : InvariantCut σ roots

variable (h : InvariantCut σ M)

namespace Interval

theorem injective : Function.Injective (roots : h.Interval → Set D.I) := by
  intro A B hab
  cases A
  cases B
  cases hab
  rfl

instance : Fintype h.Interval := by
  let := Fintype.ofFinite (Set D.I)
  exact Fintype.ofInjective _ (injective h)

instance : PartialOrder h.Interval := PartialOrder.lift _ (injective h)

instance : OrderBot h.Interval where
  bot := ⟨M, Set.Subset.rfl, h⟩
  bot_le L := L.contains

instance : OrderTop h.Interval where
  top := ⟨Set.univ, Set.subset_univ _, univ σ⟩
  le_top L := Set.subset_univ L.roots

instance : SemilatticeInf h.Interval where
  inf A B := ⟨A.roots ∩ B.roots, Set.subset_inter A.contains B.contains, A.cut.inter B.cut⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

@[simp] theorem roots_bot : (⊥ : h.Interval).roots = M := rfl
@[simp] theorem roots_top : (⊤ : h.Interval).roots = Set.univ := rfl

theorem le_iff {A B : h.Interval} : A ≤ B ↔ A.roots ⊆ B.roots := Iff.rfl

end Interval

/-- The original root sets on the entire interval for an endoscopic induction. -/
def cuts (E : RootInduction ρ σ S M) : E.Cuts h.Interval where
  roots := Interval.roots
  mono := fun _ _ h => h
  base := rfl
  full := rfl

/-- The fixed real flats of the full interval, independent of any twist. -/
def spaces (e : V ≃ₗ[ℝ] RealCocharacters D) : LeviSpaces h.Interval V :=
  (h.cuts (RootInduction.trivial h.levi)).spaces e (Interval.injective h) Interval.cut

@[simp] theorem flat (e : V ≃ₗ[ℝ] RealCocharacters D) (A : h.Interval) :
    (h.spaces e).flat A = fixedFlat e σ A.roots := rfl

theorem flat_le_iff_le (e : V ≃ₗ[ℝ] RealCocharacters D) {A B : h.Interval} :
    (h.spaces e).flat A ≤ (h.spaces e).flat B ↔ B ≤ A := A.cut.flat_le_iff e

/-- Centre products and finiteness for every contributing splitting coefficient. -/
theorem centers [Finite Γ] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
    {E : RootInduction ρ σ S M} (hd : LeviDirections σ M) (hc : E.HasChamber)
    (he : InvariantFrame σ e) : (h.cuts E).Centers (h.spaces e) :=
  (h.cuts E).centers_spaces (Interval.injective h) Interval.cut hd hc he

end InvariantCut
end Langlands.Endoscopy.Weighted
