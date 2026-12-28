import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPathRays

/-! # Regrouping signed path factors with constant-sign indices omitted -/

noncomputable section
set_option autoImplicit false

open scoped Classical Pointwise

namespace Langlands.Endoscopy.GenericIntertwining.LiftScalar.Path

variable {V W : Type*} [AddCommGroup V] [DecidableEq V] [AddCommGroup W] [DecidableEq W]
  (T : Path V) (P : Path W)

/-- An index outside the target support must have constant sign at all three vertices.
On the remaining indices the projection preserves all three signs. -/
structure Projection where
  idx : V → W
  neg : ∀ z ∈ T.support, idx (-z) = -idx z
  signs : ∀ z ∈ T.support,
    (idx z ∉ P.support ∧ (z ∈ T.P₁ ↔ T.w₁ z ∈ T.P₂) ∧
      (T.w₁ z ∈ T.P₂ ↔ T.w₂ (T.w₁ z) ∈ T.P₃)) ∨
    (idx z ∈ P.support ∧ (z ∈ T.P₁ ↔ idx z ∈ P.P₁) ∧
      (T.w₁ z ∈ T.P₂ ↔ P.w₁ (idx z) ∈ P.P₂) ∧
      (T.w₂ (T.w₁ z) ∈ T.P₃ ↔ P.w₂ (P.w₁ (idx z)) ∈ P.P₃))

namespace Projection

variable {T P} (p : Projection T P) {M : Type*} [CommMonoid M]

private theorem negative {U : Type*} [AddCommGroup U] [DecidableEq U]
    {s : Finset U} (hd : Disjoint s (-s)) {v : U} (hv : v ∈ s ∪ -s) :
    -v ∈ s ↔ v ∉ s := by
  constructor
  · exact fun h hn => Finset.disjoint_left.mp hd hn (Finset.mem_neg'.mpr h)
  · exact fun h => Finset.mem_neg'.mp ((Finset.mem_union.mp hv).resolve_left h)

/-- In particular no discarded index enters the second inversion set,
which can contain negative indices of the initial system. -/
theorem changes (z : V) (hz : z ∈ T.support) :
    (z ∈ T.first ↔ p.idx z ∈ P.first) ∧ (z ∈ T.second ↔ p.idx z ∈ P.second) ∧
    (z ∈ T.direct ↔ p.idx z ∈ P.direct) ∧ (z ∈ T.returning ↔ p.idx z ∈ P.returning) := by
  have h₂ := T.maps₁ z hz
  have h₃ := T.maps₂ _ h₂
  unfold support at hz
  simp only [first, second, direct, returning, Finset.mem_filter, hz,
    negative T.disj₂ h₂, negative T.disj₃ h₃, true_and]
  rcases p.signs z hz with ⟨hn, e, f⟩ | ⟨hp, e, f, g⟩
  · unfold support at hn
    simp [hn, e, f]
  · have hp₂ := P.maps₁ _ hp
    have hp₃ := P.maps₂ _ hp₂
    unfold support at hp
    simp only [hp, true_and, e, f, g, negative P.disj₂ hp₂, negative P.disj₃ hp₃,
      iff_self, and_self]

def fibre (β : W) := T.support.filter fun z => p.idx z = β

def group (f : V → M) (β : W) : M := ∏ z ∈ p.fibre β, f z

theorem group_neg (f : V → M) (β : W) :
    p.group f (-β) = p.group (fun z => f (-z)) β := by
  have hm {z : V} {γ : W} (h : z ∈ p.fibre γ) : -z ∈ p.fibre (-γ) := by
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨T.neg_support hz, (p.neg z hz).trans (congrArg Neg.neg he)⟩
  unfold group
  refine Finset.prod_bij' (fun z _ => -z) (fun z _ => -z) ?_ (fun _ h => hm h)
    (fun z _ => neg_neg z) (fun z _ => neg_neg z) ?_
  · exact fun _ h => by simpa using hm h
  · exact fun z _ => congrArg f (neg_neg z).symm

private theorem product (B : Finset V) (C : Finset W) (f : V → M) (hb : B ⊆ T.support)
    (hc : ∀ z ∈ T.support, z ∈ B ↔ p.idx z ∈ C) :
    (∏ β ∈ C, p.group f β) = ∏ z ∈ B, f z := by
  have maps : ∀ z ∈ B, p.idx z ∈ C := fun z hz => (hc z (hb hz)).mp hz
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to maps f)
  refine Finset.prod_congr rfl fun β hβ => ?_
  unfold group fibre
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext z
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hz, he⟩ => ⟨(hc z hz).mpr (he.symm ▸ hβ), he⟩,
    fun ⟨hz, he⟩ => ⟨hb hz, he⟩⟩

theorem prod_first (f : V → M) : (∏ β ∈ P.first, p.group f β) = ∏ z ∈ T.first, f z :=
  p.product _ _ f (Finset.filter_subset _ _) fun z hz => (p.changes z hz).1

theorem prod_second (f : V → M) : (∏ β ∈ P.second, p.group f β) = ∏ z ∈ T.second, f z :=
  p.product _ _ f (Finset.filter_subset _ _) fun z hz => (p.changes z hz).2.1

theorem prod_direct (f : V → M) : (∏ β ∈ P.direct, p.group f β) = ∏ z ∈ T.direct, f z :=
  p.product _ _ f (Finset.filter_subset _ _) fun z hz => (p.changes z hz).2.2.1

theorem prod_returning (f : V → M) :
    (∏ β ∈ P.returning, p.group f β) = ∏ z ∈ T.returning, f z :=
  p.product _ _ f (Finset.filter_subset _ _) fun z hz => (p.changes z hz).2.2.2

theorem prod_pairs (f : V → M) :
    (∏ β ∈ P.returning, p.group f β * p.group f (-β)) =
      ∏ z ∈ T.returning, f z * f (-z) := by
  rw [← p.prod_returning]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [group_neg, group, group, group, Finset.prod_mul_distrib]

end Projection
end Langlands.Endoscopy.GenericIntertwining.LiftScalar.Path
