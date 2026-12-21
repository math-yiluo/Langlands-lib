import Langlands.Endoscopy.Weighted.StandardCenters

/-! # Fixed real flats of rational Levi cuts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard InvariantFrame

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M R T : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A rational Levi root set cut by an invariant integral cocharacter. -/
def InvariantCut {D : BasedDatum} {Γ : Type*} [Group Γ] (σ : Γ →* D.datum.Aut)
    (R : Set D.I) : Prop :=
  ∃ z : D.X →ₗ[ℤ] ℤ, (∀ g x, z ((σ g).weightEquiv x) = z x) ∧
    ∀ i, i ∈ R ↔ z (D.datum.root i) = 0

namespace InvariantCut

theorem univ (σ : Γ →* D.datum.Aut) : InvariantCut σ Set.univ :=
  ⟨0, fun _ _ => rfl, by simp⟩

theorem levi (h : InvariantCut σ R) : IsLevi D σ R := by
  obtain ⟨z, hz, hr⟩ := h
  obtain ⟨y, rfl⟩ := D.datum.flip.toPerfPair.surjective z
  refine ⟨⟨y, Set.ext hr⟩, fun g => ?_⟩
  have hi (i : D.I) : (σ g).indexEquiv i ∈ R ↔ i ∈ R := by
    have a : (σ g).weightEquiv (D.datum.root i) = D.datum.root ((σ g).indexEquiv i) :=
      RootPairing.Hom.root_weightMap_apply _ _ _ _
    rw [hr, hr, ← a, hz]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨i, h, rfl⟩
    exact (hi i).mpr h
  · intro i h
    obtain ⟨j, rfl⟩ := (σ g).indexEquiv.surjective i
    exact ⟨j, (hi j).mp h, rfl⟩

variable (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- The integral direction gives a fixed vector with the very same zero roots. -/
theorem exists_vector (h : InvariantCut σ R) :
    ∃ v ∈ fixedFlat e σ R, ∀ i, i ∈ R ↔ e v (ratMap D.X (D.datum.root i)) = 0 := by
  obtain ⟨z, hz, hr⟩ := h
  obtain ⟨y, rfl⟩ := D.datum.flip.toPerfPair.surjective z
  have hv (i) : i ∈ R ↔ e (vector e y) (ratMap D.X (D.datum.root i)) = 0 := by
    rw [eval_vector, Int.cast_eq_zero]
    exact hr i
  refine ⟨vector e y, ⟨?_, ?_⟩, hv⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact (hv i).mp hi
  · intro g x
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
      change a • e (vector e y) (ratMap D.X ((σ g).weightEquiv x)) =
        a • e (vector e y) (ratMap D.X x)
      rw [eval_vector, eval_vector]
      exact congrArg (fun t : ℤ => a • (t : ℝ)) (hz g x)
    | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- Order reflection requires an invariant direction only for the smaller flat. -/
theorem flat_le_iff (h : InvariantCut σ R) : fixedFlat e σ R ≤ fixedFlat e σ T ↔ T ⊆ R := by
  constructor
  · obtain ⟨v, hv, hr⟩ := h.exists_vector e
    exact fun hl i hi => (hr i).mpr ((hl hv).1 _ ⟨i, hi, rfl⟩)
  · intro ht v hv
    exact ⟨fun x hx => hv.1 x (Set.image_mono ht hx), hv.2⟩

end InvariantCut

namespace RootInduction.Cuts
variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {E : RootInduction ρ σ S M} (C : E.Cuts ι)

/-- The metric spaces for an injective family of rational Levi cuts. -/
def spaces (e : V ≃ₗ[ℝ] RealCocharacters D) (hi : Function.Injective C.roots)
    (h : ∀ L, InvariantCut σ (C.roots L)) : LeviSpaces ι V where
  flat L := fixedFlat e σ (C.roots L)
  antitone := fun _ B hAB => ((h B).flat_le_iff e).mpr (C.mono hAB)
  injective := by
    intro A B he
    exact hi (Set.Subset.antisymm (((h B).flat_le_iff e).mp he.ge)
      (((h A).flat_le_iff e).mp he.le))

theorem centers_spaces [Finite Γ] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
    (hi : Function.Injective C.roots) (h : ∀ L, InvariantCut σ (C.roots L))
    (hd : LeviDirections σ M) (hc : E.HasChamber) (he : InvariantFrame σ e) :
    C.Centers (C.spaces e hi h) :=
  C.centers_fixed hd hc (fun L => (h L).levi) he (fun _ => rfl)

end RootInduction.Cuts
end Langlands.Endoscopy.Weighted
