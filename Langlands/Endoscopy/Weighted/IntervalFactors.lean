import Langlands.Endoscopy.Weighted.IntervalIntegrals

/-! # The scalar factors on a smaller center from one sum over the root fibers -/

noncomputable section
open Classical Module Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard GMFamily LogGerm OrbitalGerm Unramified Characters BasisRestriction
universe u v w t x y f g

variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ)) {A : Tests.{u,v}}
  (P : (h.rootCoordinates e b hr).Row A)
  {K : Type} [Fintype K] (L : h.Interval) (c : Basis K ℤ (lattice e σ L.roots))
  (γ : Dist A) {R H : h.Interval}

/-- Sum over the entire original list, with each occurrence counted. -/
def fiberFactors (j : K → ℤ) : ℝ :=
  ∑ i : P.IndexSet γ with pullChar (matrix e L b c) (P.root γ i) = j, P.scale γ i

private theorem mem_of_projected (hl : L ≤ R) (i : P.IndexSet γ)
    (hp : combine e c (fun k => (pullChar (matrix e L b c) (P.root γ i) k : ℝ)) ∈
      (h.fixedSpaces e).relative R) :
    (h.rootCoordinates e b hr).vec (P.root γ i) ∈ (h.fixedSpaces e).relative R := by
  let x := (h.rootCoordinates e b hr).vec (P.root γ i)
  rw [← projection e L b c, Submodule.starProjection_orthogonal_val] at hp
  change x ∈ (h.fixedSpaces e).relative R
  exact (sub_add_cancel x _).symm ▸ ((h.fixedSpaces e).relative R).add_mem hp
    ((h.fixedSpaces e).relative_mono hl (((h.fixedSpaces e).relative L).starProjection_apply_mem x))

/-- Every occurrence in a fiber represented in `R` comes from `R`. -/
theorem fiberFactors_eq (hl : L ≤ R) (j : restrictedList e b hr P L c γ R) :
    fiberFactors e b hr P L c γ j.val =
      ∑ i with restrictIndex e b hr P L c γ R i = j, P.factors γ R i := by
  have hj : combine e c (fun k => (j.val k : ℝ)) ∈ (h.fixedSpaces e).relative R := by
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp j.prop
    rw [← he, ← projection e L b c, Submodule.starProjection_orthogonal_val]
    exact Submodule.sub_mem _ i.prop ((h.fixedSpaces e).relative_mono hl
      (((h.fixedSpaces e).relative L).starProjection_apply_mem _))
  symm
  unfold fiberFactors
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun i _ => rfl)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hv := mem_of_projected e b hr P L c γ hl i (by rw [he]; exact hj)
    exact ⟨⟨i, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext he⟩, rfl⟩

theorem fiberFactors_smul (hl : L ≤ R) (j : restrictedList e b hr P L c γ R) :
    fiberFactors e b hr P L c γ j.val • combine e c (fun k => (j.val k : ℝ)) =
      ∑ i with restrictIndex e b hr P L c γ R i = j,
        ((h.fixedSpaces e).relative L)ᗮ.starProjection
          (P.factors γ R i • (h.rootCoordinates e b hr).vec (P.chars γ R i)) := by
  rw [fiberFactors_eq e b hr P L c γ hl j, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul]
  have he := congrArg Subtype.val (Finset.mem_filter.mp hi).2
  rw [← he]
  exact congrArg (P.factors γ R i • ·) (projection e L b c (P.chars γ R i)).symm

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {d : (K → ℤ) → ℝ}

/-- A geometric calculation at `H` determines the weighted vectors on every
intermediate list. No cancellation of a zero direction is needed. -/
theorem factors_of_upper (twist : TwistedRootRestrictionStatement.{t,w,f,g,0})
    (data : CentralizerRootData.{t,w,f,g} F ((h.fixedSpaces e).relative L)ᗮ
      (restrictIndex e b hr P L c γ H) ((h.rootCoordinates e b hr).vec ∘ P.chars γ H)
      (fun j => combine e c (fun i => (j.val i : ℝ))) (P.factors γ H) (fun j => d j.val))
    (hl : L ≤ R) (hu : R ≤ H) (j : restrictedList e b hr P L c γ R) :
    d j.val • combine e c (fun k => (j.val k : ℝ)) =
      ∑ i with restrictIndex e b hr P L c γ R i = j,
        ((h.fixedSpaces e).relative L)ᗮ.starProjection
          (P.factors γ R i • (h.rootCoordinates e b hr).vec (P.chars γ R i)) := by
  let j' : restrictedList e b hr P L c γ H :=
    ⟨j.val, restrictedList_mono e b hr P L c γ hu j.prop⟩
  have eqn := (twist (h.fixedSpaces e) L (restrictIndex e b hr P L c γ H)
    ((h.rootCoordinates e b hr).vec ∘ P.chars γ H) (fun j => combine e c (fun i => (j.val i : ℝ)))
    (P.factors γ H) (fun j => d j.val) (fun i => projection e L b c (P.chars γ H i)) data).1 j'
  rw [← fiberFactors_smul e b hr P L c γ hl j]
  refine eqn.trans (Eq.trans ?_ (fiberFactors_smul e b hr P L c γ (hl.trans hu) j').symm)
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter]

end Langlands.Endoscopy.Weighted.InvariantCut
