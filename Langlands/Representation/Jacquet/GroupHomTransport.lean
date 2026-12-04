import Langlands.Representation.Jacquet.SmoothTwist

/-! # Jacquet actions along a homomorphism mapping one radical onto another -/

noncomputable section

namespace Langlands.Jacquet

universe uR uH uG uV

variable {R : Type uR} [CommRing R] {H : Type uH} [Group H] {G : Type uG} [Group G]
  {V : Type uV} [AddCommGroup V] [Module R V]
  (f : H →* G) (ρ : Representation R G V) (U : Subgroup H) (U' : Subgroup G)

/-- Pulling the action back along a homomorphism mapping the first radical
onto the second gives the same relation submodule on the carrier. -/
theorem relations_comp_eq_of_map_eq (hU : U.map f = U') :
    relations (ρ.comp f) U = relations ρ U' := by
  rw [relations_eq_span, relations_eq_span]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨u, w⟩, rfl⟩
    exact ⟨(⟨f u, hU ▸ ⟨u.val, u.property, rfl⟩⟩, w), rfl⟩
  · rintro ⟨⟨z, w⟩, rfl⟩
    obtain ⟨u, hu, huz⟩ : z.val ∈ U.map f := hU.symm ▸ z.property
    exact ⟨(⟨u, hu⟩, w), by change ρ (f u) w - w = ρ z w - w; rw [huz]⟩

/-- The coinvariant comparison is the identity on representatives. -/
def coinvariantsCompEquiv (hU : U.map f = U') :
    Coinvariants (ρ.comp f) U ≃ₗ[R] Coinvariants ρ U' :=
  Submodule.quotEquivOfEq _ _ (relations_comp_eq_of_map_eq f ρ U U' hU)

@[simp]
theorem coinvariantsCompEquiv_mk (hU : U.map f = U') (v : V) :
    coinvariantsCompEquiv f ρ U U' hU (mk (ρ.comp f) U v) = mk ρ U' v := rfl

omit U in
/-- The coinvariants of an action pulled back to a group acting through
the whole radical coincide with the ambient radical coinvariants. -/
def coinvariantsOfRangeEquiv (hU : f.range = U') :
    Representation.Coinvariants (ρ.comp f) ≃ₗ[R] Coinvariants ρ U' := by
  apply Submodule.quotEquivOfEq
  change Submodule.span R (Set.range fun hv : H × V => ρ (f hv.1) hv.2 - hv.2) = relations ρ U'
  rw [relations_eq_span]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨a, w⟩, rfl⟩
    exact ⟨(⟨f a, hU ▸ ⟨a, rfl⟩⟩, w), rfl⟩
  · rintro ⟨⟨a, w⟩, rfl⟩
    obtain ⟨b, hb⟩ : a.val ∈ f.range := hU.symm ▸ a.property
    exact ⟨(b, w), by change ρ (f b) w - w = ρ a w - w; rw [hb]⟩

omit U in
@[simp]
theorem coinvariantsOfRangeEquiv_mk (hU : f.range = U') (v : V) :
    coinvariantsOfRangeEquiv f ρ U' hU (Representation.Coinvariants.mk (ρ.comp f) v) =
      mk ρ U' v := rfl

variable (M : Subgroup H) (M' : Subgroup G) (hM : M ≤ M'.comap f)

/-- The homomorphism on the two subgroups acting on Jacquet coinvariants. -/
def subgroupActionHom : M →* M' :=
  (f.comp M.subtype).codRestrict M' (fun m => hM m.property)

/-- If the normalizing character is pulled back along the homomorphism on
the acting subgroups, the normalized Jacquet representations agree under
transport. -/
def characterTwistedActionCompEquiv (hU : U.map f = U') (hMU : M ≤ Subgroup.normalizer U)
    (hMU' : M' ≤ Subgroup.normalizer U') (χ : M' →* Rˣ) :
    Representation.Equiv
      (characterTwistedAction (ρ.comp f) U M hMU (χ.comp (subgroupActionHom f M M' hM)))
      ((characterTwistedAction ρ U' M' hMU' χ).comp (subgroupActionHom f M M' hM)) := by
  refine Representation.Equiv.mk (coinvariantsCompEquiv f ρ U U' hU) fun m => ?_
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := mk_surjective (ρ.comp f) U v
  change coinvariantsCompEquiv f ρ U U' hU
      (characterTwistedAction (ρ.comp f) U M hMU (χ.comp (subgroupActionHom f M M' hM)) m
        (mk (ρ.comp f) U w)) =
    characterTwistedAction ρ U' M' hMU' χ (subgroupActionHom f M M' hM m)
      (coinvariantsCompEquiv f ρ U U' hU (mk (ρ.comp f) U w))
  simp only [characterTwistedAction_mk, map_smul, coinvariantsCompEquiv_mk]
  rfl

end Langlands.Jacquet
