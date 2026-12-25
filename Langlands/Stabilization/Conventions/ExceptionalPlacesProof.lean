import Langlands.Stabilization.Conventions.ExceptionalPlaces
import Langlands.Stabilization.Conventions.HyperspecialProof
import Langlands.Stabilization.Conventions.ResidueInflationProof
import Langlands.Stabilization.Conventions.PrimeBoundsProof

/-! # Comparing the exceptional sets and their enlargements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Conventions

open GroupScheme Global Endoscopy.Weighted

universe u

variable {k : Type u} [Field k] [NumberField k]

attribute [local instance] finiteValuation finiteLocal finiteAffine finitePointTopology
  CentralData.affine

omit [NumberField k] in
theorem exceptional_subset_iff (P : FinitePlace k → Prop) (V : Set (Place k)) :
    exceptional P ⊆ V ↔ (∀ w, Sum.inl w ∈ V) ∧ ∀ v : FinitePlace k, Sum.inr v ∉ V → P v := by
  constructor
  · intro h
    exact ⟨fun w => h (show Sum.inl w ∈ exceptional P from trivial),
      fun v hv => by_contra fun hn => hv (h (show Sum.inr v ∈ exceptional P from hn))⟩
  · rintro ⟨hi, hf⟩ (w | v) h
    · exact hi w
    · by_contra hv
      exact h (hf v hv)

variable {G : GroupScheme (Spec (CommRingCat.of k))} (C : CentralData G) (D : TwistingData G)

theorem CentralData.characterGood_inverse (v : FinitePlace k) :
    C.inverse.characterGood v ↔ C.characterGood v := by
  unfold CentralData.characterGood
  constructor
  · intro h K hc z hz
    have hi : (C.χ v z)⁻¹ = 1 := h K hc z hz
    exact inv_eq_one.mp hi
  · intro h K hc z hz
    change (C.χ v z)⁻¹ = 1
    exact inv_eq_one.mpr (h K hc z hz)

variable [IsAffineHom G.X.hom]

theorem commonPlaces_iff (Vfund : Set (Place k)) (B : Finset ℚ) (V : Set (Place k)) :
    (V ∈ arthurFundamentalSets C Vfund ∧ V ∈ allowed (mwSystemRam D B)) ↔
      commonPlaces C D Vfund B V := by
  simp only [arthurFundamentalSets, allowed, Set.mem_ofPred_eq, arthurRam, mwSystemRam,
    mwRam, Set.union_subset_iff, exceptional_subset_iff]
  constructor
  · rintro ⟨⟨hf, ⟨hi, ha⟩, hfnd⟩, _, ⟨_, hm⟩, _, hb⟩
    refine ⟨hf, hfnd, hi, fun v hv => ?_⟩
    obtain ⟨hg, hz, hχ⟩ := ha v hv
    obtain ⟨_, hc, hp, hn⟩ := hm v hv
    exact ⟨hg, hz, hχ, hc, hp, hn, hb v hv⟩
  · rintro ⟨hf, hfnd, hi, h⟩
    refine ⟨⟨hf, ⟨hi, ?_⟩, hfnd⟩, hf, ⟨hi, ?_⟩, hi, ?_⟩
    · intro v hv
      obtain ⟨hg, hz, hχ, _⟩ := h v hv
      exact ⟨hg, hz, hχ⟩
    · intro v hv
      obtain ⟨hg, _, _, hc, hp, hn, _⟩ := h v hv
      exact ⟨hg, hc, hp, hn⟩
    · intro v hv
      exact (h v hv).2.2.2.2.2.2

theorem mwSystemRam_finite (B : Finset ℚ) (hm : (mwRam D).Finite) (hB : 0 ∉ B) :
    (mwSystemRam D B).Finite := by
  have h := mwNumericalExceptions_finite k (absoluteRank G) (lieDimension G) B hB
  refine (hm.union (h.image (Sum.inr (α := NumberField.InfinitePlace k)))).subset ?_
  rintro p (hp | hp)
  · exact Or.inl hp
  cases p with
  | inl w => exact Or.inl trivial
  | inr v =>
    change ¬ ∀ b ∈ B, IsScaleUnit v b at hp
    push Not at hp
    exact Or.inr ⟨v, Or.inr hp, rfl⟩

theorem commonPlaces_least (Vfund : Set (Place k)) (B : Finset ℚ)
    (hf : Vfund.Finite) (ha : (arthurRam C).Finite) (hm : (mwRam D).Finite) (hB : 0 ∉ B) :
    IsLeast {V | commonPlaces C D Vfund B V} (Vfund ∪ arthurRam C ∪ mwSystemRam D B) := by
  constructor
  · apply (commonPlaces_iff C D _ _ _).mp
    have hfin := (hf.union ha).union (mwSystemRam_finite D B hm hB)
    exact ⟨⟨hfin, fun _ h => Or.inl h.symm⟩, hfin, fun _ => Or.inr⟩
  · intro V hV
    obtain ⟨⟨_, h₁⟩, _, h₂⟩ := (commonPlaces_iff C D Vfund B V).mpr hV
    exact Set.union_subset (fun _ h => h₁ h.symm) h₂

theorem ordinary_mwCentralRam (hδ : D.δ = Iso.refl G) (ha : ∀ v h, D.a v h = 1) :
    mwCentralRam C D = exceptional (fun v => groupUnramified (atFinite G v) ∧
      Nonempty (PinnedLevel (atFinite G v)) ∧
      mwLargePrime (absoluteRank G) (lieDimension G) v ∧ C.characterGood v) := by
  ext (w | v)
  · exact iff_of_true (Or.inl trivial) trivial
  · have hclass : D.classGood v := by
      intro h
      rw [ha]
      exact (residueInflation.2 (FiniteCompletion k v) (D.L v h)).1
    have hact : D.actionAt v = Iso.refl (atFinite G v) := by
      unfold TwistingData.actionAt
      rw [hδ, CategoryTheory.Functor.mapIso_refl]
    have hlevel := (hyperspecial (FiniteCompletion k v) (atFinite G v)).2.2.1
    simp only [mwCentralRam, mwRam, exceptional, Set.mem_union, Set.mem_ofPred_eq,
      Sum.elim_inr, TwistingData.extra, hclass, hact, hlevel]
    tauto

theorem exceptionalPlaces : ExceptionalPlacesStatement.{u} := by
  intro k _ _ G _ C D
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, commonPlaces_iff C D, commonPlaces_least C D,
    ordinary_mwCentralRam C D⟩
  · ext (w | v) <;> simp [mwRam, arthurRam, exceptional]
    tauto
  · ext (w | v) <;> simp [mwRam, arthurRam, exceptional]
    tauto
  · ext (w | v) <;> simp [mwCentralRam, mwRam, arthurRam, exceptional]
    tauto
  · ext (w | v) <;> simp [mwCentralRam, mwRam, arthurRam, exceptional]
    tauto
  · simp only [arthurRam, CentralData.characterGood_inverse]
    rfl
  · have hc : C.inverse.characterGood = C.characterGood :=
      funext fun v => propext (C.characterGood_inverse v)
    rw [mwCentralRam, hc, mwCentralRam]
  · intro V
    exact and_congr_right' (exceptional_subset_iff _ V)
  · intro V
    exact and_congr_right' (exceptional_subset_iff _ V)

end Langlands.Stabilization.Conventions
