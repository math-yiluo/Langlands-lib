import Langlands.Correspondence.Laumon.CondensedCharacterComparison

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ArtinSchreierTrace

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} (Y : Over X)

attribute [local implicit_reducible] condensedUnit
attribute [local irreducible] CondensedRing.upperStar
  CondensedRing.upperStarLowerStarAdjunction
attribute [local instance] CondensedRing.moduleLowerStarMonoidal

/-- The canonical map sending constants to coefficient functions on the source of a scheme over
the base: the lax monoidal unit of direct image. -/
def condensedCoverUnit :
    condensedUnit Λ X ⟶ (CondensedRing.lowerStar Λ Y.hom).obj (condensedUnit Λ Y.left) :=
  Functor.LaxMonoidal.ε (CondensedRing.lowerStar Λ Y.hom)

private theorem coefficientLift_eq_laxUnit {S T : Scheme.{u}} (g : T ⟶ S) :
    Mod.regularLift ((CondensedRing.lowerStar Λ g).obj (condensedUnit Λ T))
        (MonObj.one ≫ condensedPushforwardHom Λ g) =
      Functor.LaxMonoidal.ε (CondensedRing.lowerStar Λ g) := by
  rw [condensedCoefficientLift_eq_adjunct Λ g,
    Adjunction.IsMonoidal.leftAdjoint_ε (adj := CondensedRing.upperStarLowerStarAdjunction Λ g),
    Functor.Monoidal.εIso_inv, Adjunction.homEquiv_unit]

private theorem laxUnit_preserved
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    (H : C ⥤ C) (G : C ⥤ D) [H.LaxMonoidal] [G.LaxMonoidal]
    (c : H ⋙ G ⟶ G) [NatTrans.IsMonoidal c] :
    Functor.LaxMonoidal.ε G ≫ (G.map (Functor.LaxMonoidal.ε H) ≫ c.app (𝟙_ C)) =
      Functor.LaxMonoidal.ε G := by
  rw [← Category.assoc, ← Functor.LaxMonoidal.comp_ε, NatTrans.IsMonoidal.unit]

theorem condensedCoverUnit_invariant (a : Y ⟶ Y) :
    condensedCoverUnit Λ Y ≫ condensedPull Λ a = condensedCoverUnit Λ Y := by
  let H := CondensedRing.lowerStar Λ a.left
  let G := CondensedRing.lowerStar Λ Y.hom
  let c : H ⋙ G ⟶ G := (CondensedRing.lowerStarComp Λ a.left Y.hom).hom ≫
    (CondensedRing.lowerStarCongr Λ (Over.w a)).hom
  have := CondensedRing.moduleLowerStarCompIsMonoidal Λ a.left Y.hom
  have := CondensedRing.moduleLowerStarCongrIsMonoidal Λ (Over.w a)
  let : NatTrans.IsMonoidal c := by dsimp only [c]; infer_instance
  have ht : condensedPull Λ a = G.map (Functor.LaxMonoidal.ε H) ≫ c.app (condensedUnit Λ Y.left) := by
    unfold condensedPull
    exact congrArg (fun t ↦ G.map t ≫ c.app (condensedUnit Λ Y.left)) (coefficientLift_eq_laxUnit Λ a.left)
  exact (congrArg (fun t ↦ condensedCoverUnit Λ Y ≫ t) ht).trans (laxUnit_preserved H G c)

private theorem condensedCoverUnit_adjoint_isIso :
    IsIso ((CondensedRing.upperStar Λ Y.hom).map (condensedCoverUnit Λ Y) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ Y.hom).counit.app (condensedUnit Λ Y.left)) := by
  let A := CondensedRing.upperStarLowerStarAdjunction Λ Y.hom
  have h := A.map_ε_comp_counit_app_unit
  exact h.symm ▸ inferInstanceAs
    (IsIso (Functor.Monoidal.εIso (CondensedRing.upperStar Λ Y.hom)).inv)

/-- The constant functions split off the cover pushforward when the cover is finite
étale and surjective, the deck action is transitive on geometric fibres, and the order
of the deck group is a unit in the global sections of the coefficient ring. -/
def condensedCoverUnitRetract [IsFinite Y.hom] [Etale Y.hom] (hs : Function.Surjective Y.hom.base)
    (G : Type u) [AddCommGroup G] [Fintype G] (σ : Multiplicative G →* Aut Y)
    (hq : IsUnit (Fintype.card G : MonObj.Γ Λ))
    (ht : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (a b : Spec (.of Ω) ⟶ Y.left), a ≫ Y.hom = b ≫ Y.hom →
        ∃ g : G, a = b ≫ (σ (Multiplicative.ofAdd g)).asIso.hom.left) :
    Retract (condensedUnit Λ X)
      ((CondensedRing.lowerStar Λ Y.hom).obj (condensedUnit Λ Y.left)) := by
  let i := condensedCoverUnit Λ Y
  let e := condensedProjector Λ G Y (fun a ↦ (σ (Multiplicative.ofAdd a)).asIso.hom) 1
  have hi : CondensedEigenmap Λ Y G σ 1 i := by
    refine ⟨fun a ↦ ?_, condensedCoverUnit_adjoint_isIso Λ Y⟩
    rw [condensedCoverUnit_invariant]
    simp only [AddChar.one_apply, map_one, End.one_asHom]
    change i = i ≫ (CondensedRing.lowerStar Λ Y.hom).map (𝟙 (condensedUnit Λ Y.left))
    exact ((congrArg (fun f ↦ i ≫ f) ((CondensedRing.lowerStar Λ Y.hom).map_id
      (condensedUnit Λ Y.left))).trans (Category.comp_id i)).symm
  have h : IsIso (i ≫ factorThruImage e.asHom) :=
    isIso_condensedEigenmap_factor Λ Y hs G σ 1 hq ht i hi
  exact ⟨i, factorThruImage e.asHom ≫ inv (i ≫ factorThruImage e.asHom), by
    rw [← Category.assoc, IsIso.hom_inv_id]⟩

private theorem comp_weightedSum_eq_zero
    {C : Type*} [Category* C] [Preadditive C] {R : Type*} [CommRing R]
    {G : Type*} [Fintype G] {M P : C} (β : R →+* End P) (i : M ⟶ P)
    (d : G → (P ⟶ P)) (w : G → R) (hd : ∀ a, i ≫ d a = i)
    (hw : ∑ a : G, w a = 0) :
    i ≫ (∑ a : G, End.of (d a ≫ (β (w a)).asHom)).asHom = 0 := by
  classical
  have hb : ∑ a : G, β (w a) = 0 := by rw [← map_sum, hw, map_zero]
  calc
    _ = i ≫ (∑ a : G, β (w a)).asHom := by
      simp only [End.sum_asHom, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Category.assoc, hd]
    _ = _ := by rw [hb, End.zero_asHom, comp_zero]

/-- A character with zero sum annihilates the constant functions. -/
theorem condensedCoverUnit_comp_factorThruImage_eq_zero (G : Type u) [AddCommGroup G] [Fintype G]
    (σ : G → (Y ⟶ Y)) (χ : AddChar G (MonObj.Γ Λ)) (hχ : ∑ a : G, χ (-a) = 0) :
    condensedCoverUnit Λ Y ≫ factorThruImage (condensedProjector Λ G Y σ χ).asHom = 0 := by
  let : CommRing (MonObj.Γ Λ) := inferInstance
  let i := condensedCoverUnit Λ Y
  let β : MonObj.Γ Λ →+* End ((CondensedRing.lowerStar Λ Y.hom).obj (condensedUnit Λ Y.left)) :=
    ((CondensedRing.lowerStar Λ Y.hom).mapEndRingHom (condensedUnit Λ Y.left)).comp
      (Mod.regularEndRingHom.comp (MonObj.Γ.mapFunctor (upperStarFromPoint Y.left) (R := Λ)))
  let c := Ring.inverse (Fintype.card G : MonObj.Γ Λ)
  have hw : ∑ a : G, c * χ (-a) = 0 := (Finset.mul_sum _ _ _).symm.trans
    (by rw [hχ, mul_zero])
  apply (cancel_mono (image.ι _)).1
  rw [Category.assoc, image.fac, zero_comp]
  unfold condensedProjector
  exact comp_weightedSum_eq_zero β i (fun a ↦ condensedPull Λ (σ a))
    (fun a ↦ c * χ (-a)) (fun a ↦ condensedCoverUnit_invariant Λ Y (σ a)) hw

end AlgebraicGeometry.ArtinSchreierTrace
