import Langlands.AbelianScheme.CurveAlbaneseBaseChangeStatement
import Langlands.AbelianScheme.FiniteSeparableWeilRestrictionStatement

/-! # Base change of the Albanese property of a curve, from Weil restrictions

For a morphism `g : S' ⟶ S` along which every abelian scheme over `S'` has a Weil restriction
that is an abelian scheme over `S`, the Albanese property of a curve over `S`
(`Langlands.AbelianScheme.IsAlbanese`) is preserved by base change along `g`
(`isAlbanese_baseChange`). With `Langlands.AbelianScheme.FiniteSeparableWeilRestrictionStatement`
this gives `Langlands.AbelianScheme.CurveAlbaneseBaseChangeStatement`
(`curveAlbaneseBaseChange_of_weilRestriction`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.AbelianScheme.CurveAlbaneseWeilRestriction

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

section WeilRestriction

variable {B' : AbelianScheme S'} {R : AbelianScheme S} (ε : (baseChange g).obj R ⟶ B')

/-- The map `p ↦ (p ×_S S') ≫ ε` from `S`-morphisms `T ⟶ R` to `S'`-morphisms
`T ×_S S' ⟶ B'`. -/
abbrev weilMap (T : Over S) (p : T ⟶ R.X) : (Over.pullback g).obj T ⟶ B'.X :=
  (Over.pullback g).map p ≫ (groupHom ε).hom.hom

/-- The map `weilMap` is natural in the test object `T`. -/
theorem weilMap_comp {T T₁ : Over S} (h : T₁ ⟶ T) (p : T ⟶ R.X) :
    weilMap g ε T₁ (h ≫ p) = (Over.pullback g).map h ≫ weilMap g ε T p := by
  simp only [weilMap, Functor.map_comp]
  exact Category.assoc _ _ _

/-- The unit section of `R` corresponds to the unit section of `B'`. -/
theorem weilMap_toUnit_one (T : Over S) :
    weilMap g ε T (toUnit T ≫ η[R.X]) = toUnit ((Over.pullback g).obj T) ≫ η[B'.X] := by
  have h1 : (Over.pullback g).map (toUnit T) =
      toUnit ((Over.pullback g).obj T) ≫ Functor.LaxMonoidal.ε (Over.pullback g) :=
    (Functor.Monoidal.toUnit_ε _ _).symm
  have h2 : η[((baseChange g).obj R).X] ≫ (groupHom ε).hom.hom = η[B'.X] :=
    IsMonHom.one_hom _
  simp only [weilMap, Functor.map_comp, Category.assoc, h1]
  rw [← h2]
  rfl

/-- A morphism `α : J ⟶ R` whose image under the Weil restriction bijection is a
homomorphism is itself a homomorphism. -/
theorem isMonHom_of_weilMap (hR : ∀ T : Over S, Function.Bijective (weilMap g ε T))
    {J : AbelianScheme S} (f' : (baseChange g).obj J ⟶ B') (α : J.X ⟶ R.X)
    (hα : weilMap g ε J.X α = (groupHom f').hom.hom) : IsMonHom α where
  one_hom := by
    apply (hR (𝟙_ (Over S))).injective
    rw [← cancel_epi (Functor.LaxMonoidal.ε (Over.pullback g))]
    have e1 : Functor.LaxMonoidal.ε (Over.pullback g) ≫ weilMap g ε _ (η[J.X] ≫ α) =
        η[((baseChange g).obj J).X] ≫ (groupHom f').hom.hom := by
      rw [weilMap_comp, hα]
      rfl
    have e2 : Functor.LaxMonoidal.ε (Over.pullback g) ≫ weilMap g ε _ η[R.X] =
        η[((baseChange g).obj R).X] ≫ (groupHom ε).hom.hom := by
      rfl
    rw [e1, e2, IsMonHom.one_hom, IsMonHom.one_hom]
  mul_hom := by
    apply (hR (J.X ⊗ J.X)).injective
    rw [← cancel_epi (Functor.LaxMonoidal.μ (Over.pullback g) J.X J.X)]
    have e1 : Functor.LaxMonoidal.μ (Over.pullback g) J.X J.X ≫ weilMap g ε _ (μ[J.X] ≫ α) =
        μ[((baseChange g).obj J).X] ≫ (groupHom f').hom.hom := by
      rw [weilMap_comp, hα]
      rfl
    have e2 : Functor.LaxMonoidal.μ (Over.pullback g) J.X J.X ≫
        weilMap g ε _ ((α ⊗ₘ α) ≫ μ[R.X]) =
        ((Over.pullback g).map α ⊗ₘ (Over.pullback g).map α) ≫
          μ[((baseChange g).obj R).X] ≫ (groupHom ε).hom.hom := by
      rw [weilMap_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural, Category.assoc]
      rfl
    have h3 : μ[((baseChange g).obj R).X] ≫ (groupHom ε).hom.hom =
        ((groupHom ε).hom.hom ⊗ₘ (groupHom ε).hom.hom) ≫ μ[B'.X] := IsMonHom.mul_hom _
    have h4 : μ[((baseChange g).obj J).X] ≫ (groupHom f').hom.hom =
        ((groupHom f').hom.hom ⊗ₘ (groupHom f').hom.hom) ≫ μ[B'.X] := IsMonHom.mul_hom _
    rw [e1, e2]
    refine h4.trans ((congrArg (fun k => (k ⊗ₘ k) ≫ μ[B'.X]) hα.symm).trans ?_)
    exact (MonoidalCategory.tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm.trans
      (congrArg (((Over.pullback g).map α ⊗ₘ (Over.pullback g).map α) ≫ ·) h3.symm)

end WeilRestriction

/-- Vanishing on the diagonal, stated in `Over S`: for an `S`-scheme `X` and a morphism
`k : X ×_S X ⟶ Y` to a monoid object, the diagonal followed by `k` is the unit section exactly
when the same holds for the underlying morphisms of schemes. -/
theorem lift_id_comp_eq_iff {X Y : Over S} [MonObj Y] (k : X ⊗ X ⟶ Y) :
    lift (𝟙 X) (𝟙 X) ≫ k = toUnit X ≫ η[Y] ↔
      pullback.diagonal X.hom ≫ k.left = X.hom ≫ η[Y].left :=
  ⟨fun h => congrArg CommaMorphism.left h, fun h => Over.OverMorphism.ext h⟩

/-- Let `g : S' ⟶ S` be a morphism such that every abelian scheme `B'` over `S'` has a Weil
restriction: an abelian scheme `R` over `S` and a homomorphism `ε : R ×_S S' ⟶ B'` for which
`weilMap g ε T` is bijective for every `S`-scheme `T`. If `(J, F)` has the Albanese property of a
curve `c : C ⟶ S`, then `F' = F ×_S S'`, a morphism `C' ×_{S'} C' ⟶ J ×_S S'` with
`C' = C ×_S S'`, has first component `C' ×_{S'} C' ⟶ C ×_S C ⟶ J` and `(J ×_S S', F')` has the
Albanese property of `C' ⟶ S'`. -/
theorem isAlbanese_baseChange
    (hW : ∀ B' : AbelianScheme S', ∃ (R : AbelianScheme S) (ε : (baseChange g).obj R ⟶ B'),
      ∀ T : Over S, Function.Bijective (weilMap g ε T))
    {C : Scheme.{u}} (c : C ⟶ S) (J : AbelianScheme S) (F : pullback c c ⟶ J.X.left)
    (hJ : IsAlbanese c J F) :
    ∃ F' : pullback (pullback.snd c g) (pullback.snd c g) ⟶ ((baseChange g).obj J).X.left,
      F' ≫ pullback.fst J.X.hom g =
          pullback.map (pullback.snd c g) (pullback.snd c g) c c
            (pullback.fst c g) (pullback.fst c g) g pullback.condition.symm
            pullback.condition.symm ≫ F ∧
        IsAlbanese (pullback.snd c g) ((baseChange g).obj J) F' := by
  obtain ⟨hF1, hF2, hF3⟩ := hJ
  obtain ⟨FX, rfl⟩ : ∃ FX : Over.mk c ⊗ Over.mk c ⟶ J.X, FX.left = F :=
    ⟨Over.homMk F hF1, rfl⟩
  have hFX : lift (𝟙 _) (𝟙 _) ≫ FX = toUnit _ ≫ η[J.X] := (lift_id_comp_eq_iff FX).2 hF2
  refine ⟨(Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c) ≫
    (Over.pullback g).map FX).left, ?_, Over.w _, ?_, ?_⟩
  · have e1 : ((Over.pullback g).map FX).left ≫ pullback.fst J.X.hom g =
        pullback.fst _ g ≫ FX.left := pullback.lift_fst _ _ _
    have e2 : (Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c)).left ≫
        pullback.fst (Over.mk c ⊗ Over.mk c).hom g =
          pullback.map (pullback.snd c g) (pullback.snd c g) c c
            (pullback.fst c g) (pullback.fst c g) g pullback.condition.symm
            pullback.condition.symm := by
      apply pullback.hom_ext
      · rw [Category.assoc]
        exact (Over.μ_pullback_left_fst_fst (f := g) (Over.mk c) (Over.mk c)).trans
          (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc]
        exact (Over.μ_pullback_left_fst_snd (f := g) (Over.mk c) (Over.mk c)).trans
          (pullback.lift_snd _ _ _).symm
    show ((Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c)).left ≫
      ((Over.pullback g).map FX).left) ≫ pullback.fst J.X.hom g = _
    rw [Category.assoc, e1, ← Category.assoc, e2]
  · refine (lift_id_comp_eq_iff (X := (Over.pullback g).obj (Over.mk c))
      (Y := ((baseChange g).obj J).X) _).1 ?_
    have e : lift (𝟙 ((Over.pullback g).obj (Over.mk c))) (𝟙 _) ≫
        Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c) =
          (Over.pullback g).map (lift (𝟙 _) (𝟙 _)) := by
      simpa using Functor.Monoidal.lift_μ (Over.pullback g) (𝟙 (Over.mk c)) (𝟙 (Over.mk c))
    have e2 : lift (𝟙 ((Over.pullback g).obj (Over.mk c))) (𝟙 _) ≫
        Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c) ≫
          (Over.pullback g).map FX =
        toUnit ((Over.pullback g).obj (Over.mk c)) ≫ Functor.LaxMonoidal.ε (Over.pullback g) ≫
          (Over.pullback g).map η[J.X] := by
      rw [← Category.assoc, e, ← CategoryTheory.Functor.map_comp, hFX,
        CategoryTheory.Functor.map_comp, ← Functor.Monoidal.toUnit_ε, Category.assoc]
    exact e2
  · intro B' φ' hφ'1 hφ'2
    obtain ⟨φX, rfl⟩ : ∃ φX : (Over.pullback g).obj (Over.mk c) ⊗
        (Over.pullback g).obj (Over.mk c) ⟶ B'.X, φX.left = φ' := ⟨Over.homMk φ' hφ'1, rfl⟩
    have hφX : lift (𝟙 _) (𝟙 _) ≫ φX = toUnit _ ≫ η[B'.X] := (lift_id_comp_eq_iff φX).2 hφ'2
    obtain ⟨R, ε, hR⟩ := hW B'
    obtain ⟨φ0, hφ0⟩ := (hR (Over.mk c ⊗ Over.mk c)).surjective
      (Functor.OplaxMonoidal.δ (Over.pullback g) (Over.mk c) (Over.mk c) ≫ φX)
    have hφ0d : lift (𝟙 _) (𝟙 _) ≫ φ0 = toUnit _ ≫ η[R.X] := by
      apply (hR (Over.mk c)).injective
      rw [weilMap_comp, hφ0, weilMap_toUnit_one, ← Functor.Monoidal.lift_μ_assoc,
        Functor.Monoidal.μ_δ_assoc, CategoryTheory.Functor.map_id]
      exact hφX
    obtain ⟨f, hf, hfu⟩ := hF3 R φ0.left (Over.w φ0) ((lift_id_comp_eq_iff φ0).1 hφ0d)
    have hf' : FX ≫ (groupHom f).hom.hom = φ0 := Over.OverMorphism.ext hf
    refine ⟨(baseChange g).map f ≫ ε, ?_, ?_⟩
    · change ((Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c) ≫
        (Over.pullback g).map FX) ≫ weilMap g ε J.X (groupHom f).hom.hom).left = φX.left
      rw [Category.assoc, ← weilMap_comp, hf', hφ0, Functor.Monoidal.μ_δ_assoc]
    · intro h' hh'
      obtain ⟨α, hα⟩ := (hR J.X).surjective (groupHom h').hom.hom
      have := isMonHom_of_weilMap g ε hR h' α hα
      have hh'' : (Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c) ≫
          (Over.pullback g).map FX) ≫ (groupHom h').hom.hom = φX := Over.OverMorphism.ext hh'
      have hh3 : (Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c) ≫
          (Over.pullback g).map FX) ≫ weilMap g ε J.X α = φX :=
        (congrArg (fun k => (Functor.LaxMonoidal.μ (Over.pullback g) (Over.mk c) (Over.mk c) ≫
          (Over.pullback g).map FX) ≫ k) hα).trans hh''
      have hα' : FX ≫ α = φ0 := by
        apply (hR _).injective
        rw [weilMap_comp, hφ0, ← hh3, Category.assoc, Functor.Monoidal.δ_μ_assoc]
      have ha : (Additive.ofMul (Grp.homMk α) : J ⟶ R) = f :=
        hfu _ (congrArg CommaMorphism.left hα')
      refine Grp.hom_ext _ _ ?_
      change (groupHom h').hom.hom = weilMap g ε J.X (groupHom f).hom.hom
      rw [← hα, ← ha]
      rfl

/-- The reduction: if Weil restrictions of abelian schemes along finite separable field
extensions exist as abelian schemes, then the Albanese property of a curve is stable under
finite separable extension of the base field. -/
theorem curveAlbaneseBaseChange_of_weilRestriction
    (h : FiniteSeparableWeilRestrictionStatement.{u}) : CurveAlbaneseBaseChangeStatement.{u} := by
  intro L L' _ _ _ C c J F hfin hsep _ hJ
  exact isAlbanese_baseChange (Spec.algebraMap L L') (fun B' => h L L' hfin hsep B') c J F hJ

end Langlands.AbelianScheme.CurveAlbaneseWeilRestriction
