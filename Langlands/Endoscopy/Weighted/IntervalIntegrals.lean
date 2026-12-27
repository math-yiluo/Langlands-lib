import Langlands.Endoscopy.Weighted.UnitLeviValues
import Langlands.Endoscopy.Weighted.PointInduction

/-! # The original and induced intervals of moving unit integrals -/

noncomputable section
open Classical Module Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified BasisRestriction LeviRootRow
universe u v w s t x y m l₁ l₂ l₃

namespace LeviRootRow
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]

/-- Isolate the starting Levi in the interval of the original deformation. -/
def fromBottom (H : ι) : Option {R : ι // ⊥ < R ∧ R ≤ H} ≃ ↥(segment ⊥ H) where
  toFun
    | none => ⟨⊥, mem_segment.mpr ⟨le_rfl, bot_le⟩⟩
    | some R => ⟨R, mem_segment.mpr ⟨bot_le, R.prop.2⟩⟩
  invFun R := if h : R.val = ⊥ then none else some
    ⟨R, lt_of_le_of_ne bot_le (Ne.symm h), (mem_segment.mp R.prop).2⟩
  left_inv := by
    rintro (_ | R)
    · exact dite_eq_left rfl
    · exact dite_eq_right R.prop.1.ne'
  right_inv := by
    rintro ⟨R, hR⟩
    by_cases h : R = ⊥
    · subst R
      simp
    · simp [h]

end LeviRootRow

namespace LeviRootCoordinates.Row
variable {ι I : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι] [OrderTop ι] [Fintype I]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : LeviSpaces ι E} {C : LeviRootCoordinates D I} {A : Tests.{u,v}} (P : Row C A)
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {shift : Torus F I → Module.End ℂ (Dist A)} {γ : Dist A} {H : ι} {T : LeviRootRow D H}

/-- One quotient calculation at the original center, using all the roots in `H`. -/
def originalMoving (shift : Torus F I → Module.End ℂ (Dist A)) (γ : Dist A)
    (T : LeviRootRow D H) : Prop :=
  T.MovingValues.{t,m,w,l₁,l₂,l₃,w} ⊥ C.characters (C.vec ∘ P.chars γ H) (P.chars γ H)
    (P.factors γ H) (fun R a => (P.J R.val H).r (P.induce R.val (shift a γ))) ((P.form H).r γ)

theorem original_of_moving (h : P.originalMoving.{u,v,w,t,m,l₁,l₂,l₃} shift γ T) :
    γ ∈ P.descent.originalPairs.{u,v,t,w,m,l₁,l₂,l₃} shift H := by
  have he (R : segment ⊥ H) (a : Torus F I) :
      P.descent.coeff γ a R.val = onFlat (D.relative R.val ⊓ (D.relative ⊥)ᗮ)
        (C.vec ∘ P.chars γ H) (weight (P.chars γ H) (P.factors γ H) a) := by
    rw [P.original (mem_segment.mp R.prop).2, D.relative_bot, Submodule.bot_orthogonal_eq_top, inf_top_eq]
    exact signedBasis _ _ _ _ _ (P.factors γ H) (P.chars γ H) _ _ F a
  unfold originalMoving at h
  simp only [WeightedDescent.originalPairs, Set.mem_ofPred_eq]
  refine h.pair (fromBottom H) ?_ ?_
  · intro r a
    refine Eq.trans ?_ (he (fromBottom H r) a)
    cases r with
    | none => exact (ite_eq_left (rfl : (⊥ : ι) = ⊥)).symm
    | some R => exact (ite_eq_right R.prop.1.ne').symm
  · rintro (_ | R)
    · exact funext fun a => (P.unit H (shift a γ)).symm
    · rfl

end LeviRootCoordinates.Row

namespace BasisRestriction

/-- An inclusion of lists that hits every nonzero entry on a flat preserves
the moment there when the weights agree. -/
theorem onFlat_inclusion {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (V : Submodule ℝ E)
    (q : Ω → Ω') (x : Ω' → E) (z : Ω' → ℂ) (hi : Function.Injective q)
    (hs : ∀ j, x j ∈ V → x j ≠ 0 → ∃ i, q i = j) :
    onFlat V (x ∘ q) (z ∘ q) = onFlat V x z := by
  apply onFlat_fibers
  intro j hj hn
  obtain ⟨i, rfl⟩ := hs j hj hn
  refine Eq.trans (Finset.sum_eq_single_of_mem i ?_ ?_) rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  · intro k hk hki
    exact (hki (hi (Finset.mem_filter.mp hk).2)).elim

end BasisRestriction

namespace InvariantCut
open Nonstandard Characters
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ)) {A : Tests.{u,v}}
  (P : (h.rootCoordinates e b hr).Row A)
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {K : Type} [Fintype K] (L : h.Interval) (c : Basis K ℤ (lattice e σ L.roots))
  (γ : Dist A) {R H : h.Interval}

theorem restrictedList_mono (hR : R ≤ H) :
    restrictedList e b hr P L c γ R ⊆ restrictedList e b hr P L c γ H := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image.mpr ⟨⟨i.val, (h.fixedSpaces e).relative_mono hR i.prop⟩,
    Finset.mem_univ _, rfl⟩

/-- An image in the relative space of `R` has a preimage in the original list
for `R`, because projection to the smaller center removes a vector in `L`. -/
theorem mem_restrictedList (hl : L ≤ R) (j : restrictedList e b hr P L c γ H)
    (hj : combine e c (fun k => (j.val k : ℝ)) ∈ (h.fixedSpaces e).relative R) :
    j.val ∈ restrictedList e b hr P L c γ R := by
  rcases j with ⟨j, hj'⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj'
  let x := (h.rootCoordinates e b hr).vec (P.chars γ H i)
  have hp : ((h.fixedSpaces e).relative L)ᗮ.starProjection x ∈ (h.fixedSpaces e).relative R := by
    rw [show ((h.fixedSpaces e).relative L)ᗮ.starProjection x = _ from
      projection e L b c (P.chars γ H i)]
    exact hj
  have hx : x ∈ (h.fixedSpaces e).relative R := by
    rw [Submodule.starProjection_orthogonal_val] at hp
    exact (sub_add_cancel x _).symm ▸ ((h.fixedSpaces e).relative R).add_mem hp
      ((h.fixedSpaces e).relative_mono hl (((h.fixedSpaces e).relative L).starProjection_apply_mem x))
  exact Finset.mem_image.mpr ⟨⟨i.val, hx⟩, Finset.mem_univ _, rfl⟩

/-- On the normal space for `L ≤ R` one can use the common list of `H`. -/
theorem smallerCoefficient_upper (hl : L ≤ R) (hR : R ≤ H) (d : (K → ℤ) → ℝ) (a : Torus F K) :
    smallerCoefficient e b hr P L c γ R d a =
      onFlat ((h.fixedSpaces e).relative R ⊓ ((h.fixedSpaces e).relative L)ᗮ)
        (fun j : restrictedList e b hr P L c γ H => combine e c (fun i => (j.val i : ℝ)))
        (weight Subtype.val (fun j => d j.val) a) := by
  let q : ↥(restrictedList e b hr P L c γ R) → ↥(restrictedList e b hr P L c γ H) :=
    fun i => ⟨i, restrictedList_mono e b hr P L c γ hR i.prop⟩
  refine onFlat_inclusion _ q (fun j => combine e c (fun i => (j.val i : ℝ)))
    (weight Subtype.val (fun j => d j.val) a) ?_ ?_
  · intro i j he
    have hij : (q i).val = (q j).val := congrArg Subtype.val he
    exact Subtype.ext hij
  · intro j hj _
    exact ⟨⟨j.val, mem_restrictedList e b hr P L c γ hl j hj.1⟩, rfl⟩

namespace InductionRows
variable {e b hr P L c γ} {a : Torus F I → OrbitalTranslation A}
  {C : Type s} [TopologicalSpace C] [TopologicalSpace A.Index] {p : A.Index → C}
  {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  {q : ∀ R, (P.target R).Index → Y R} {N : InductionRows e b hr P p q}
  [TopologicalSpace (P.target L).Index] (S : N.Stages a L c)
  {T : LeviRootRow (h.fixedSpaces e) H} {d : (K → ℤ) → ℝ}

/-- Test the induced points using the one restricted list from the upper Levi. -/
def Stages.movingPoints (γ : Dist A) (T : LeviRootRow (h.fixedSpaces e) H) (d : (K → ℤ) → ℝ) :
    Set (Dist (P.target L)) :=
  {η | T.MovingValues.{t,m,w,l₁,l₂,l₃,w} L (L.cut.rootCoordinates e c hr).characters
    (fun j : restrictedList e b hr P L c γ H => combine e c (fun i => (j.val i : ℝ)))
    Subtype.val (fun j => d j.val) (fun R i => (P.J R.val H).r
      ((S.term R.val (mem_segment.mp R.prop).1).induce ((S.translate i).onDist η))) ((P.J L H).r η)}

theorem Stages.movingPoints_subset :
    S.movingPoints.{u,v,w,s,t,x,y,m,l₁,l₂,l₃} γ T d ⊆
      S.pointValues.{u,v,w,s,t,x,y,s,m,l₁,l₂,l₃} H
        (fun R => smallerCoefficient e b hr P L c γ R d) := by
  intro η hη
  simp only [movingPoints, pointValues, Set.mem_ofPred_eq] at hη ⊢
  refine hη.pair (Equiv.refl ↥(segment L H)) ?_ (fun _ => rfl)
  intro R i
  obtain ⟨hl, hR⟩ := mem_segment.mp R.prop
  exact smallerCoefficient_upper e b hr P L c γ hl hR d i

theorem Stages.detected_of_moving {O : OrbitalSpace (P.target L) (q L)}
    {B : O.PointMeasures} {x₀ : C}
    (hd : (N.term L).Detected B x₀ γ (S.movingPoints.{u,v,w,s,t,x,y,m,l₁,l₂,l₃} γ T d)) :
    (N.term L).Detected B x₀ γ (S.pointValues.{u,v,w,s,t,x,y,s,m,l₁,l₂,l₃} H
      (fun R => smallerCoefficient e b hr P L c γ R d)) := by
  intro f hf
  exact hd f fun i hi hm => hf i hi (S.movingPoints_subset hm)

end InductionRows
end InvariantCut
end Langlands.Endoscopy.Weighted
