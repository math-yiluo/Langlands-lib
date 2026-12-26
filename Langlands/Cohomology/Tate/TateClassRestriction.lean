import Langlands.ClassFieldTheory.Local.ClassFormationTransferLawsProof
import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.PositiveRestriction

/-! # Tate classes on subgroups and corestrictions of cup products -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

namespace Langlands.Tate

open TateTheorem

set_option backward.isDefEq.respectTransparency false

variable {G : Type u} [Group G] [Fintype G]

section Transport

variable (A : Rep.{u} IntegralScalar.{u} G) (D : Subgroup G) [Fintype D] (S : Subgroup D)

/-- The image of a subgroup of `D` in `G`. -/
abbrev imageSubgroup : Subgroup G := S.map D.subtype

/-- A subgroup of `D` is isomorphic to its image in `G`. -/
abbrev imageEquiv : S ≃* imageSubgroup D S :=
  S.equivMapOfInjective D.subtype D.subtype_injective

omit [Fintype G] [Fintype D] in
theorem imageEquiv_symm_coe (g : imageSubgroup D S) :
    (((imageEquiv D S).symm g : S) : D) = (g : G) := by
  have h := congrArg (fun x : imageSubgroup D S => (x : G)) ((imageEquiv D S).apply_symm_apply g)
  exact h

/-- Cohomology of the image of `S` in `G` is that of `S` acting through `D`. -/
def imageCohomologyIso (n : ℕ) :
    groupCohomology (Rep.res (imageSubgroup D S).subtype A) n ≅
      groupCohomology (Rep.res S.subtype (Rep.res D.subtype A)) n :=
  groupCohomology.mapIso (imageEquiv D S).symm (LinearEquiv.refl _ _)
    (fun g => by
      apply LinearMap.ext
      intro x
      change A.ρ (g : G) x = A.ρ ((((imageEquiv D S).symm g : S) : D) : G) x
      rw [imageEquiv_symm_coe]) n

omit [Fintype G] [Fintype D] in
theorem imageCohomologyIso_restriction (n : ℕ) (a : groupCohomology A n) :
    (imageCohomologyIso A D S n).hom
        ((groupCohomology.map (imageSubgroup D S).subtype (𝟙 _) n).hom a) =
      (groupCohomology.map S.subtype (𝟙 _) n).hom
        ((groupCohomology.map D.subtype (𝟙 _) n).hom a) := by
  change ((groupCohomology.map (imageSubgroup D S).subtype (𝟙 _) n) ≫
    (imageCohomologyIso A D S n).hom).hom a =
    ((groupCohomology.map D.subtype (𝟙 _) n) ≫ groupCohomology.map S.subtype (𝟙 _) n).hom a
  rw [imageCohomologyIso, groupCohomology.mapIso_hom, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp]
  congr 1

end Transport

/-- A Tate class restricts to a Tate class on every subgroup. -/
theorem IsTateClass.res {A : Rep.{u} IntegralScalar.{u} G} {a : groupCohomology A 2}
    (ha : IsTateClass A a) (D : Subgroup G) [Fintype D] :
    IsTateClass (Rep.res D.subtype A) ((groupCohomology.map D.subtype (𝟙 _) 2).hom a) := by
  intro S
  obtain ⟨h1, h2, h3⟩ := ha (imageSubgroup D S)
  let e1 := imageCohomologyIso A D S 1
  let e2 := imageCohomologyIso A D S 2
  refine ⟨h1.of_iso e1.symm, ?_, ?_⟩
  · rw [← imageCohomologyIso_restriction]
    rw [show addOrderOf (e2.hom.hom ((groupCohomology.map (imageSubgroup D S).subtype (𝟙 _) 2).hom a)) =
        addOrderOf ((groupCohomology.map (imageSubgroup D S).subtype (𝟙 _) 2).hom a) from
      addOrderOf_injective e2.hom.hom.toAddMonoidHom
        (e2.toLinearEquiv.injective) _]
    rw [h2]
    exact Nat.card_congr (imageEquiv D S).toEquiv.symm
  · intro y
    obtain ⟨m, hm⟩ := h3 (e2.inv.hom y)
    refine ⟨m, ?_⟩
    rw [← imageCohomologyIso_restriction]
    have := congrArg e2.hom.hom hm
    rw [show e2.hom.hom (e2.inv.hom y) = y from e2.inv_hom_id_apply y, map_zsmul] at this
    exact this

section Image

variable (C X : Rep.{u} IntegralScalar.{u} G) [Module.Free IntegralScalar.{u} X]
  (u : groupCohomology C 2)

/-- The Tate class of degree two corresponding to an ordinary class. -/
abbrev tateClassTwo : tateCohomology C 2 := ((TateCohomology.isoGroupCohomology 2).app C).inv u

theorem restriction_tateClassTwo (D : Subgroup G) [Fintype D] [Fintype (G ⧸ D)] :
    restriction D C 2 (tateClassTwo C u) =
      tateClassTwo (Rep.res D.subtype C) ((groupCohomology.map D.subtype (𝟙 _) 2).hom u) := by
  rw [restriction_two_apply]
  congr 2
  exact Iso.inv_hom_id_apply ((TateCohomology.isoGroupCohomology 2).app C) u

omit [Module.Free IntegralScalar.{u} X] in
/-- Corestriction of the cup product with the restricted class is the cup product with the
corestriction. -/
theorem corestriction_tensorH2Cup (D : Subgroup G) [Fintype D] [Fintype (G ⧸ D)] (n : ℤ)
    (y : tateCohomology (Rep.res D.subtype X) n) :
    corestriction D (C ⊗ X) (2 + n)
        (tensorH2Cup (Rep.res D.subtype C) (Rep.res D.subtype X) n
          ((groupCohomology.map D.subtype (𝟙 _) 2).hom u) y) =
      tensorH2Cup C X n u (corestriction D X n y) := by
  change corestriction D (C ⊗ X) (2 + n)
      (tensorCup (Rep.res D.subtype C) (Rep.res D.subtype X) 2 n
        (tateClassTwo (Rep.res D.subtype C) ((groupCohomology.map D.subtype (𝟙 _) 2).hom u)) y) =
    tensorCup C X 2 n (tateClassTwo C u) (corestriction D X n y)
  rw [← restriction_tateClassTwo]
  exact tensorCup_corestriction_left D C X 2 n (tateClassTwo C u) y

/-- Corestrictions from a subgroup of the cup products with a Tate class are the cup products
of the Tate class with corestrictions. -/
theorem range_corestriction_tensor (hu : IsTateClass C u) (D : Subgroup G) [Fintype D]
    [Fintype (G ⧸ D)] (n : ℤ) :
    LinearMap.range (corestriction D (C ⊗ X) (2 + n)) =
      Submodule.map (tensorH2Cup C X n u) (LinearMap.range (corestriction D X n)) := by
  have hbij := freeTensorCup D (Rep.res D.subtype C) (Rep.res D.subtype X)
    ((groupCohomology.map D.subtype (𝟙 _) 2).hom u) (hu.res D) n
  have key := corestriction_tensorH2Cup C X u D n
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hbij.2 z
    exact ⟨corestriction D X n y, LinearMap.mem_range_self _ _, (key y).symm⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, key y⟩

variable (I : Rep.{u} IntegralScalar.{u} G) (π : I ⟶ C)

omit [Module.Free IntegralScalar.{u} X] in
/-- If the restriction of `u` to `D` lifts to `I`, then the cup product of `u` with a
corestriction from `D` comes from `I ⊗ X`. -/
theorem tensorH2Cup_corestriction_mem_range (D : Subgroup G) [Fintype D] [Fintype (G ⧸ D)]
    (n : ℤ) (w : groupCohomology (Rep.res D.subtype I) 2)
    (hw : (groupCohomology.map (MonoidHom.id D) ((Rep.resFunctor D.subtype).map π) 2).hom w =
      (groupCohomology.map D.subtype (𝟙 _) 2).hom u)
    (y : tateCohomology (Rep.res D.subtype X) n) :
    tensorH2Cup C X n u (corestriction D X n y) ∈
      LinearMap.range ((tateCohomologyFunctor (2 + n)).map (π ⊗ₘ 𝟙 X)).hom := by
  rw [← corestriction_tensorH2Cup, ← hw]
  have hnat : tateClassTwo (Rep.res D.subtype C)
      ((groupCohomology.map (MonoidHom.id D) ((Rep.resFunctor D.subtype).map π) 2).hom w) =
      (tateCohomologyFunctor 2).map ((Rep.resFunctor D.subtype).map π)
        (tateClassTwo (Rep.res D.subtype I) w) := by
    have := ConcreteCategory.congr_hom
      ((TateCohomology.isoGroupCohomology 2).inv.naturality ((Rep.resFunctor D.subtype).map π)) w
    simp only [ConcreteCategory.comp_apply] at this
    exact this
  change corestriction D (C ⊗ X) (2 + n)
      (tensorCup (Rep.res D.subtype C) (Rep.res D.subtype X) 2 n
        (tateClassTwo (Rep.res D.subtype C)
          ((groupCohomology.map (MonoidHom.id D) ((Rep.resFunctor D.subtype).map π) 2).hom w)) y) ∈ _
  rw [hnat]
  have hy : y = (tateCohomologyFunctor n).map (𝟙 (Rep.res D.subtype X)) y := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hy, ← tensorCup_naturality]
  refine ⟨corestriction D (I ⊗ X) (2 + n)
    (tensorCup (Rep.res D.subtype I) (Rep.res D.subtype X) 2 n
      (tateClassTwo (Rep.res D.subtype I) w) y), ?_⟩
  exact corestriction_naturality D (2 + n) (π ⊗ₘ 𝟙 X) _

/-- The image of the cohomology of `I ⊗ X` in that of `C ⊗ X`, when it is generated by
corestrictions from subgroups on which the restriction of `u` lifts to `I`. -/
theorem range_tensor_map_eq (hu : IsTateClass C u) {ι : Type*} (D : ι → Subgroup G)
    [∀ i, Fintype (D i)] [∀ i, Fintype (G ⧸ D i)] (n : ℤ)
    (hsupp : LinearMap.range ((tateCohomologyFunctor (2 + n)).map (π ⊗ₘ 𝟙 X)).hom ≤
      ⨆ i, LinearMap.range (corestriction (D i) (C ⊗ X) (2 + n)))
    (hlift : ∀ i, ∃ w : groupCohomology (Rep.res (D i).subtype I) 2,
      (groupCohomology.map (MonoidHom.id (D i)) ((Rep.resFunctor (D i).subtype).map π) 2).hom w =
        (groupCohomology.map (D i).subtype (𝟙 _) 2).hom u) :
    LinearMap.range ((tateCohomologyFunctor (2 + n)).map (π ⊗ₘ 𝟙 X)).hom =
      Submodule.map (tensorH2Cup C X n u) (⨆ i, LinearMap.range (corestriction (D i) X n)) := by
  apply le_antisymm
  · refine hsupp.trans (iSup_le fun i => ?_)
    rw [range_corestriction_tensor C X u hu (D i) n]
    exact Submodule.map_mono (le_iSup (fun i => LinearMap.range (corestriction (D i) X n)) i)
  · rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := hlift i
    exact tensorH2Cup_corestriction_mem_range C X u I π (D i) n w hw y

end Image

end Langlands.Tate
