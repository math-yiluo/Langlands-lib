import Langlands.GroupTheory.ExtensionCentralPushout

/-! # Kernel, image and centrality of a central pushout

For a central extension `1 → A → E → B → 1` and a homomorphism `j` from `A` to the centre of a
group `D`, this file describes the kernel and the image of the map from `E` to the central
pushout, and shows that the pushout extension is central when `D` is commutative. -/

namespace Langlands.GroupTheory

variable {A E B D : Type*} [Group A] [Group E] [Group B] [Group D]
variable (S : GroupExtension A E B) (hS : S.inl.range ≤ Subgroup.center E)
  (j : A →* Subgroup.center D)

/-- The kernel of the map from the old middle group to the central pushout is the image of the
kernel of the pushout map. -/
theorem ker_centralPushoutFromOld :
    (centralPushoutFromOld S hS j).ker = j.ker.map S.inl := by
  ext e
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  constructor
  · intro he
    have hrel : ((1 : D), e) ∈ centralPushoutRelation S hS j :=
      (QuotientGroup.eq_one_iff _).mp he
    obtain ⟨a, ha⟩ := (mem_centralPushoutRelation S hS j _).mp hrel
    have h1 : ((j a : D))⁻¹ = 1 := congrArg Prod.fst ha
    exact ⟨a, MonoidHom.mem_ker.mpr (Subtype.ext (inv_eq_one.mp h1)), congrArg Prod.snd ha⟩
  · rintro ⟨a, ha, rfl⟩
    have h1 : centralPushoutInl S hS j (j a) = centralPushoutFromOld S hS j (S.inl a) :=
      DFunLike.congr_fun (centralPushout_agree S hS j) a
    rw [← h1, MonoidHom.mem_ker.mp ha, Subgroup.coe_one, map_one]

/-- If the pushout map is onto the new kernel, the old middle group maps onto the central
pushout. -/
theorem centralPushoutFromOld_surjective (hj : ∀ d : D, ∃ a : A, (j a : D) = d) :
    Function.Surjective (centralPushoutFromOld S hS j) := by
  intro z
  obtain ⟨⟨d, e⟩, rfl⟩ := QuotientGroup.mk'_surjective (centralPushoutRelation S hS j) z
  obtain ⟨a, rfl⟩ := hj d
  have h1 : centralPushoutInl S hS j (j a) = centralPushoutFromOld S hS j (S.inl a) :=
    DFunLike.congr_fun (centralPushout_agree S hS j) a
  refine ⟨S.inl a * e, ?_⟩
  change _ = centralPushoutQuotient S hS j ((j a : D), e)
  rw [centralPushoutQuotient_pair, map_mul, h1]

/-- A central pushout with commutative new kernel is a central extension. -/
theorem centralPushoutExtension_central (hD : ∀ d d' : D, d * d' = d' * d) :
    (centralPushoutExtension S hS j).inl.range ≤ Subgroup.center (CentralPushout S hS j) := by
  rintro _ ⟨d, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro z
  obtain ⟨⟨d', e⟩, rfl⟩ := QuotientGroup.mk'_surjective (centralPushoutRelation S hS j) z
  change centralPushoutQuotient S hS j (d', e) * centralPushoutInl S hS j d =
    centralPushoutInl S hS j d * centralPushoutQuotient S hS j (d', e)
  rw [centralPushoutQuotient_pair, mul_assoc, ← (centralPushout_commute S hS j d e).eq,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hD]

end Langlands.GroupTheory
