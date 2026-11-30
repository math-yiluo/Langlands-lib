import Langlands.BushnellKutzko.BetaExtension
import Langlands.BushnellKutzko.ExtensionCharacter
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple

/-! # Character comparison for `β`-extensions -/

noncomputable section

open ValuativeRel Representation

namespace Langlands.BushnellKutzko

universe uF uV uW uW₁ uW₂

variable {F : Type uF} [Field F] [ValuativeRel F]
  {V : Type uV} [AddCommGroup V] [Module F V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁]
  {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂]
  {L : LatticeChain 𝒪[F] F V} {n : ℤ} {β : Module.End F V}
  {tail : List (Module.End F V)}

local notation "G" => (Module.End F V)ˣ
local notation "J" => simpleJ L n β tail
local notation "J₁" => simpleJGroup L n β tail 1
local notation "N" => Subgroup.subgroupOf J₁ J
local notation "i" => Subgroup.inclusion (simpleJGroup_one_le_simpleJ L n β tail)

/-- The character comparison in BK93 (5.2.2)(ii), before identifying the
centralizer-intertwined characters with residue determinant characters.
The dimension premise is the centralizer clause of BK93 (5.1.8). -/
theorem betaExtension_iff_intertwined_character_twist
    (η : Representation ℂ J₁ W) (hη : η.IsIrreducible)
    (hN : Subgroup.Normal N)
    (hrank : ∀ y ∈ centralizerUnitGroup β,
      Module.finrank ℂ (intertwiningSpace η η y) = 1)
    (κ : Representation ℂ J W₁) (hκ : IsBetaExtension L n β tail η κ)
    [FiniteDimensional ℂ W₂] (κ' : Representation ℂ J W₂) (hκ's : IsSmoothRepresentation κ') :
    IsBetaExtension L n β tail η κ' ↔
      ∃ ξ : J →* ℂˣ,
        (∀ j : J, (j : G) ∈ J₁ → ξ j = 1) ∧
        (∀ y ∈ centralizerUnitGroup β, y ∈ characterSelfIntertwining ξ) ∧
        Nonempty (Equiv κ' (κ.tprod (characterRepresentation ξ))) := by
  let := hκ.1
  obtain ⟨e⟩ := hκ.2.2.1
  constructor
  · intro hκ'
    obtain ⟨e'⟩ := hκ'.2.2.1
    let := hN
    let s := Subgroup.subgroupOfEquivOfLe (simpleJGroup_one_le_simpleJ L n β tail)
    have hirr : IsIrreducible (κ.comp (Subgroup.subtype N)) :=
      (Langlands.CentralEigenspaceSplitting.isIrreducible_iff_of_equiv
        (compRepresentationEquiv e s.toMonoidHom)).mpr
        (Langlands.Induction.isIrreducible_comp_of_surjective η s.toMonoidHom s.surjective hη)
    obtain ⟨ξ, hξ, ⟨t⟩⟩ := exists_character_twist_of_equiv_restriction
      N κ κ' hirr (compRepresentationEquiv (e.trans e'.symm) s.toMonoidHom)
    have htriv : ∀ j : J, (j : G) ∈ J₁ → ξ j = 1 := fun _ hj => hξ hj
    refine ⟨ξ, htriv, ?_, ⟨t.symm.trans (tprodCharacterEquivTwist κ ξ).symm⟩⟩
    intro y hy
    apply character_of_intertwines_twist κ ξ (simpleJGroup_one_le_simpleJ L n β tail) htriv y
      (hκ.2.2.2 y hy) ((selfIntertwines_iff_of_equiv t y).mpr (hκ'.2.2.2 y hy))
    exact (intertwiningSpaceCongr e y).finrank_eq.trans (hrank y hy)
  · rintro ⟨ξ, htriv, hξ, ⟨t⟩⟩
    let t₀ := t.trans (tprodCharacterEquivTwist κ ξ)
    have hrestrict : Equiv (κ'.comp i) (κ.comp i) :=
      Representation.Equiv.mk t₀.toLinearEquiv fun j => by
        have hj := t₀.isIntertwining' (i j)
        change t₀.toLinearMap ∘ₗ κ' (i j) = ((ξ (i j) : ℂ) • κ (i j)) ∘ₗ t₀.toLinearMap at hj
        rw [htriv (i j) j.2, Units.val_one, one_smul] at hj
        exact hj
    refine ⟨inferInstance, hκ's, ⟨hrestrict.trans e⟩, fun y hy => ?_⟩
    exact (selfIntertwines_iff_of_equiv t₀ y).mpr
      (intertwines_twist_of_character κ ξ y (hκ.2.2.2 y hy) (hξ y hy))

/-- Equivalence on the ambient representation transports a beta extension,
including its smoothness in the lattice-filtration convention. -/
theorem isBetaExtension_of_equiv
    {η : Representation ℂ J₁ W} {κ : Representation ℂ J W₁} {κ' : Representation ℂ J W₂}
    (e : Equiv κ κ') (hκ : IsBetaExtension L n β tail η κ) :
    IsBetaExtension L n β tail η κ' := by
  let := hκ.1
  obtain ⟨M, m, hm⟩ := hκ.2.1
  obtain ⟨r⟩ := hκ.2.2.1
  refine ⟨FiniteDimensional.of_surjective e.toLinearMap e.surjective,
    ⟨M, m, fun j hj => ?_⟩, ⟨(compRepresentationEquiv e.symm i).trans r⟩, fun y hy => ?_⟩
  · rw [← e.conj_apply_self j]
    change e.toLinearEquiv.conjRingEquiv (κ j) = 1
    rw [hm j hj, map_one]
  · exact (selfIntertwines_iff_of_equiv e y).mp (hκ.2.2.2 y hy)

/-- A `β`-extension on any finite-dimensional complex carrier can be moved
to the coordinate space in `BetaExtensionStatement`. -/
theorem betaExtension_on_coordinates {η : Representation ℂ J₁ W}
    {κ : Representation ℂ J W₁} (hκ : IsBetaExtension L n β tail η κ) :
    ∃ (d : ℕ) (κ₀ : Representation ℂ J (Fin d → ℂ)), IsBetaExtension L n β tail η κ₀ := by
  classical
  let := hκ.1
  let e := (Module.finBasis ℂ W₁).equivFun
  let κ₀ : Representation ℂ J (Fin (Module.finrank ℂ W₁) → ℂ) :=
    e.conjRingEquiv.toMonoidHom.comp κ
  have t : Equiv κ κ₀ := Representation.Equiv.mk e fun j => by
    apply LinearMap.ext
    intro v
    change e (κ j v) = e (κ j (e.symm (e v)))
    rw [e.symm_apply_apply]
  exact ⟨_, κ₀, isBetaExtension_of_equiv t hκ⟩

end Langlands.BushnellKutzko
