import Langlands.Endoscopy.Weighted.FlatQuotient
import Langlands.Endoscopy.Weighted.RealCoroots
import Langlands.Endoscopy.Weighted.PairedInterval
import Langlands.Endoscopy.Weighted.PairedWeightSpacesProof

/-! # Realizing the paired center lattices in the given invariant metric -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PairedInterval
open Nonstandard Submodule
open scoped TensorProduct

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ}

private theorem coroot_span (M : LeviPair ρ) :
    span ℚ (ψ.push '' A.coroots M.first) = span ℚ (B.coroots M.second) := by
  have he : (fun x => ℚ ∙ x) '' (ψ.push '' A.coroots M.first) =
      (fun x => ℚ ∙ x) '' B.coroots M.second := by
    rw [Set.image_image]
    exact M.coroots
  have h := congrArg sSup he
  rw [span_eq_iSup_of_singleton_spans, iSup_image]
  simpa only [sSup_eq_iSup, iSup_image, ← span_eq_iSup_of_singleton_spans] using h

private theorem differences (ρ : CommonAction ψ Γ) :
    span ℚ (ψ.push '' (ratMap A.Y '' {z | ∃ (g : Γ) (y : A.Y),
      z = y - (ρ.first g).coweightEquiv.symm y})) =
    span ℚ {z | ∃ (g : Γ) (y : B.YQ),
      z = y - (ρ.second g).coweightEquiv.symm.baseChange ℤ ℚ _ _ y} := by
  have eq (g : Γ) (y : A.Y) :
      ψ.push (ratMap A.Y (y - (ρ.first g).coweightEquiv.symm y)) =
        ψ.push (ratMap A.Y y) - (ρ.second g).coweightEquiv.symm.baseChange ℤ ℚ _ _
          (ψ.push (ratMap A.Y y)) := by
    rw [map_sub, map_sub, (ρ.compat g).2.2.2]
    rfl
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨_, ⟨_, ⟨g, y, rfl⟩, rfl⟩, rfl⟩
    exact subset_span ⟨g, _, eq g y⟩
  · apply span_le.mpr
    rintro _ ⟨g, z, rfl⟩
    obtain ⟨x, rfl⟩ := ψ.push.surjective z
    induction x using TensorProduct.inductionOn with
    | tmul q y =>
      rw [← mul_one q, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul,
        ← smul_sub]
      apply smul_mem
      exact subset_span ⟨_, ⟨_, ⟨g, y, rfl⟩, rfl⟩, eq g y⟩
    | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hx hy

/-- The rational projection through the isogeny has precisely the expected kernel. -/
theorem kernel (M : LeviPair ρ) :
    LinearMap.ker (M.relations.mkQ.comp ψ.push.toLinearMap) =
      span ℚ (ratMap A.Y '' (centerRelations A ρ.first M.first : Set A.Y)) := by
  rw [LinearMap.ker_comp, ker_mkQ]
  apply Submodule.map_injective_of_injective ψ.push.injective
  rw [map_comap_eq_of_surjective ψ.push.surjective]
  let U : Set A.Y := {z | ∃ (g : Γ) (y : A.Y), z = y - (ρ.first g).coweightEquiv.symm y}
  let S := A.datum.coroot '' M.first
  have hs : ratMap A.Y '' (centerRelations A ρ.first M.first : Set A.Y) =
      (span ℤ (ratMap A.Y '' (U ∪ S)) : Set A.YQ) := by
    change ((span ℤ U ⊔ span ℤ S).map (ratMap A.Y) : Set A.YQ) = _
    rw [← span_union, map_span]
  rw [hs, span_span_of_tower, Set.image_union, span_union, Submodule.map_sup, map_span, map_span]
  change M.relations = span ℚ (ψ.push '' (ratMap A.Y '' U)) ⊔ span ℚ (ψ.push '' (ratMap A.Y '' S))
  rw [show ratMap A.Y '' S = A.coroots M.first from Set.image_image _ _ _,
    coroot_span M, differences ρ]
  rfl

variable (I : PairedInterval M ι) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : LeviSpaces ι V}
  {e : V ≃ₗ[ℝ] RealCocharacters A}

/-- The first presentation in the common rational quotient, using the original metric. -/
def flatQuotient (he : InvariantFrame ρ.first e)
    (hG : ∀ H, G.flat H = fixedFlat e ρ.first (I.pair H).first) :
    I.first.FlatQuotient G A.YQ where
  a := (ratMap A.Y).toAddMonoidHom
  F := M.relations.mkQ.comp ψ.push.toLinearMap
  onto := M.relations.mkQ_surjective.comp ψ.push.surjective
  factors _ := rfl
  kernel := by
    change _ = span ℚ (ratMap A.Y '' (centerRelations A ρ.first (I.pair ⊥).first : Set A.Y))
    rw [I.base, kernel]
  e := InvariantFrame.cocharacterEquiv e
  flat L := by
    rw [hG]
    exact he.relation_space _

/-- Realization of the paired lattice comparison, including the common central directions. -/
def realization (he : InvariantFrame ρ.first e)
    (hG : ∀ H, G.flat H = fixedFlat e ρ.first (I.pair H).first) : I.first.Realization G :=
  (I.flatQuotient he hG).realization

/-- Comparison on the two fixed flats in the coordinates prescribed for paired local data. -/
theorem compare_fixed (he : InvariantFrame ρ.first e)
    (hG : ∀ H, G.flat H = fixedFlat e ρ.first (I.pair H).first)
    {G' : LeviSpaces ι V}
    (hG' : ∀ H, G'.flat H = fixedFlat (e.trans (realPush ψ)) ρ.second (I.pair H).second)
    (L U W : ι) :
    G.e I.cuts₁.Z L U W * (pairedScalar M (I.pair U) : ℝ) * (pairedScalar M (I.pair W) : ℝ) =
      (pairedScalar M (I.pair L) : ℝ) * G'.e I.cuts₂.Z L U W := by
  apply I.compare (LinearIsometry.id : V →ₗᵢ[ℝ] V) _ (I.realization he hG).complements
  intro H
  rw [hG, hG']
  have h := ((pairedWeightSpaces.{0} ρ e).2.2 (I.pair H)).2.1
  exact h.symm.trans (Submodule.map_id _).symm

end Langlands.Endoscopy.Weighted.PairedInterval
