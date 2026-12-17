import Langlands.GroupScheme.FppfTorsor
import Langlands.GroupScheme.Descent.DisjointGroupGluing

/-! # Torsors over a disjoint decomposition of the base -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.MonoidalActionMap

namespace Langlands.GroupScheme.Descent.DisjointTorsors

section Points

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]
variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal] {M X : C} [MonObj M] [ModObj M X]

attribute [local instance] mappedModObj

/-- A monoidal functor carries the action on generalized points to the image action. -/
theorem map_smul {W : C} (g : W ⟶ M) (x : W ⟶ X) :
    F.map (g • x) = F.map g • F.map x := by
  rw [Hom.smul_def, Hom.smul_def, F.map_comp, ← Functor.Monoidal.lift_μ, Category.assoc]
  rfl

end Points

section Transport

variable {C : Type*} [Category C] [MonoidalCategory C]
variable {D : Type*} [Category D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal] {M X : C} [MonObj M] {N Y : D} [MonObj N] [ModObj N Y]
  (φ : F.obj M ⟶ N) (e : F.obj X ≅ Y)

/-- An action of `N` on `Y`, transported to an action of `F.obj M` on `F.obj X` along a
map `φ : F.obj M ⟶ N` and an isomorphism `e : F.obj X ≅ Y`, precomposed with the
comparison `F.obj (M ⊗ X) ⟶ F.obj M ⊗ F.obj X`. -/
def transportedSmul : F.obj (M ⊗ X) ⟶ F.obj X :=
  Functor.OplaxMonoidal.δ F M X ≫ (φ ⊗ₘ e.hom) ≫ γ[N, Y] ≫ e.inv

theorem map_one_smul (hη : F.map η[M] ≫ φ = Functor.OplaxMonoidal.η F ≫ η[N]) :
    F.map (η[M] ▷ X) ≫ transportedSmul F φ e = F.map (λ_ X).hom := by
  have h : η[N] ▷ Y ≫ γ[N, Y] = (λ_ Y).hom := ModObj.one_smul (M := N) Y
  rw [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor]
  simp only [transportedSmul, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  congr 1
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, hη, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
    reassoc_of% h, leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

theorem map_mul_smul
    (hμ : F.map μ[M] ≫ φ = Functor.OplaxMonoidal.δ F M M ≫ (φ ⊗ₘ φ) ≫ μ[N])
    (σ : M ⊗ X ⟶ X) (hσ : F.map σ = transportedSmul F φ e) :
    F.map (μ[M] ▷ X) ≫ transportedSmul F φ e =
      F.map (α_ M M X).hom ≫ F.map (M ◁ σ) ≫ transportedSmul F φ e := by
  have h : μ[N] ▷ Y ≫ γ[N, Y] = (α_ N N Y).hom ≫ N ◁ γ[N, Y] ≫ γ[N, Y] :=
    ModObj.mul_smul (M := N) Y
  have key : ((Functor.OplaxMonoidal.δ F M M ≫ (φ ⊗ₘ φ) ≫ μ[N]) ⊗ₘ e.hom) ≫ γ[N, Y] =
      Functor.OplaxMonoidal.δ F M M ▷ F.obj X ≫ (α_ _ _ _).hom ≫
        (φ ⊗ₘ ((φ ⊗ₘ e.hom) ≫ γ[N, Y])) ≫ γ[N, Y] :=
    calc ((Functor.OplaxMonoidal.δ F M M ≫ (φ ⊗ₘ φ) ≫ μ[N]) ⊗ₘ e.hom) ≫ γ[N, Y]
        = Functor.OplaxMonoidal.δ F M M ▷ F.obj X ≫ ((φ ⊗ₘ φ) ⊗ₘ e.hom) ≫ μ[N] ▷ Y ≫
            γ[N, Y] := by
          rw [tensorHom_comp_whiskerRight_assoc, whiskerRight_comp_tensorHom_assoc]
      _ = Functor.OplaxMonoidal.δ F M M ▷ F.obj X ≫ ((φ ⊗ₘ φ) ⊗ₘ e.hom) ≫
            (α_ N N Y).hom ≫ N ◁ γ[N, Y] ≫ γ[N, Y] := by rw [h]
      _ = _ := by rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]
  rw [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerLeft, hσ]
  simp only [transportedSmul, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  congr 1
  rw [whiskerRight_comp_tensorHom_assoc, hμ, reassoc_of% key, ← whiskerLeft_comp_assoc,
    Functor.Monoidal.μ_δ_assoc, whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Transport

section Shear

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]

/-- Invertibility of the shear map `(m, x) ↦ (m • x, x)` is invariant under transporting the
action along isomorphisms of the acting monoid and of the object acted upon. -/
theorem isIso_leftSMul_of_iso {N N' Y A : D} [MonObj N] [MonObj N'] [ModObj N Y]
    [ModObj N' A] [IsIso (ModObj.leftSMul N Y)] (φ : N' ≅ N) (e : A ≅ Y)
    (h : γ[N', A] = (φ.hom ⊗ₘ e.hom) ≫ γ[N, Y] ≫ e.inv) : IsIso (ModObj.leftSMul N' A) := by
  have : ModObj.leftSMul N' A =
      (φ.hom ⊗ₘ e.hom) ≫ ModObj.leftSMul N Y ≫ (e.inv ⊗ₘ e.inv) := by
    ext <;> simp [ModObj.leftSMul, h]
  rw [this]
  infer_instance

theorem lift_transported {W N' N Y A : D} [MonObj N] [ModObj N Y]
    (φ : N' ⟶ N) (e : A ≅ Y) (g : W ⟶ N') (x : W ⟶ A) :
    (lift g x ≫ (φ ⊗ₘ e.hom) ≫ γ[N, Y] ≫ e.inv) ≫ e.hom =
      lift (g ≫ φ) (x ≫ e.hom) ≫ γ[N, Y] := by
  simp

end Shear

variable {I : Type u} {S : Scheme.{u}} {Z : I → Scheme.{u}} (p : ∀ i, Z i ⟶ S)
  [IsIso (Sigma.desc p)] {G : GroupScheme S}
  (P : ∀ i, FppfTorsor ((baseChange (p i)).obj G))

/-- The disjoint union of the underlying schemes of a family of torsors. -/
def underlying : Over S :=
  Over.mk (Sigma.desc fun i => (P i).X.hom ≫ p i)

omit [IsIso (Sigma.desc p)] in
theorem underlying_hom :
    (underlying p P).hom = Limits.Sigma.map (fun i => (P i).X.hom) ≫ Sigma.desc p := by
  refine Sigma.hom_ext _ _ fun i => ?_
  simp [underlying]

/-- A component of the disjoint union is a genuine pullback. -/
theorem component_isPullback (i : I) :
    IsPullback (Sigma.ι (fun j => (P j).X.left) i) (P i).X.hom
      (underlying p P).hom (p i) := by
  have s := (P2MW.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap.AlgebraicGeometry.SigmaMapU4.isPullback_sigmaι_sigmaMap
    (fun j => (P j).X.hom) i).flip
  have t : IsPullback (Sigma.ι Z i) (𝟙 (Z i)) (Sigma.desc p) (p i) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  have h := s.paste_vert t
  rw [Category.comp_id, ← underlying_hom] at h
  exact h

/-- The restriction of the disjoint union to a component is that component. -/
def componentIso (i : I) :
    (Over.pullback (p i)).obj (underlying p P) ≅ (P i).X :=
  Over.isoMk (component_isPullback p P i).isoPullback.symm
    (component_isPullback p P i).isoPullback_inv_snd

/-- The action on a component, transported to the restriction of the disjoint union. -/
def smulComponent (i : I) :
    (Over.pullback (p i)).obj (G.X ⊗ underlying p P) ⟶
      (Over.pullback (p i)).obj (underlying p P) :=
  transportedSmul (Over.pullback (p i)) (N := ((baseChange (p i)).obj G).X) (Y := (P i).X)
    (𝟙 _) (componentIso p P i)

/-- The action of `G` on the disjoint union, assembled from the components. -/
def smul : G.X ⊗ underlying p P ⟶ underlying p P :=
  DisjointComponents.overHom p (smulComponent p P)

theorem map_smul_component (i : I) :
    (Over.pullback (p i)).map (smul p P) = smulComponent p P i :=
  DisjointComponents.map_overHom p _ i

omit [IsIso (Sigma.desc p)] in
theorem map_unit (i : I) :
    (Over.pullback (p i)).map η[G.X] ≫
        (𝟙 _ : (Over.pullback (p i)).obj G.X ⟶ ((baseChange (p i)).obj G).X) =
      Functor.OplaxMonoidal.η (Over.pullback (p i)) ≫ η[((baseChange (p i)).obj G).X] := by
  change _ ≫ 𝟙 _ = _ ≫ Functor.LaxMonoidal.ε (Over.pullback (p i)) ≫
    (Over.pullback (p i)).map η[G.X]
  simp

omit [IsIso (Sigma.desc p)] in
theorem map_mul (i : I) :
    (Over.pullback (p i)).map μ[G.X] ≫
        (𝟙 _ : (Over.pullback (p i)).obj G.X ⟶ ((baseChange (p i)).obj G).X) =
      Functor.OplaxMonoidal.δ (Over.pullback (p i)) G.X G.X ≫
        ((𝟙 _ : (Over.pullback (p i)).obj G.X ⟶ ((baseChange (p i)).obj G).X) ⊗ₘ
          (𝟙 _ : (Over.pullback (p i)).obj G.X ⟶ ((baseChange (p i)).obj G).X)) ≫
        μ[((baseChange (p i)).obj G).X] := by
  change _ ≫ 𝟙 _ = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ (Over.pullback (p i)) G.X G.X ≫
    (Over.pullback (p i)).map μ[G.X]
  simp

/-- The assembled action of `G` on the disjoint union. -/
@[instance_reducible] def modObj : ModObj G.X (underlying p P) where
  smul := smul p P
  one_smul := DisjointComponents.overHom_ext p fun i => by
    rw [Functor.map_comp, map_smul_component]
    exact map_one_smul (Over.pullback (p i)) (N := ((baseChange (p i)).obj G).X) (Y := (P i).X)
      _ _ (map_unit p i)
  mul_smul := DisjointComponents.overHom_ext p fun i => by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, map_smul_component]
    exact map_mul_smul (Over.pullback (p i)) (N := ((baseChange (p i)).obj G).X) (Y := (P i).X)
      _ _ (map_mul p i) _ (map_smul_component p P i)

attribute [local instance] mappedModObj in
theorem isIso_map_leftSMul (i : I) :
    letI := modObj p P
    IsIso ((Over.pullback (p i)).map (ModObj.leftSMul G.X (underlying p P))) := by
  let _ : ModObj G.X (underlying p P) := modObj p P
  let F := Over.pullback (p i)
  have h : IsIso (ModObj.leftSMul (F.obj G.X) (F.obj (underlying p P))) := by
    refine isIso_leftSMul_of_iso (N := ((baseChange (p i)).obj G).X) (Y := (P i).X)
      (Iso.refl _) (componentIso p P i) ?_
    change Functor.LaxMonoidal.μ F G.X (underlying p P) ≫ F.map (smul p P) = _
    rw [map_smul_component]
    simp only [smulComponent, transportedSmul, Iso.refl_hom]
    exact Functor.Monoidal.μ_δ_assoc _ _ _ _
  rw [mapped_leftSMul] at h
  have : IsIso (F.map (ModObj.leftSMul G.X (underlying p P)) ≫
      Functor.OplaxMonoidal.δ F (underlying p P) (underlying p P)) :=
    IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ F G.X (underlying p P)) _
  exact IsIso.of_isIso_comp_right _ (Functor.OplaxMonoidal.δ F (underlying p P) (underlying p P))

set_option backward.isDefEq.respectTransparency.types false in
/-- The torsor over `S` assembled from torsors over the components of a decomposition of `S`
as the disjoint union of the `Z i`. -/
def assemble : FppfTorsor G where
  X := underlying p P
  action := modObj p P
  flat := by
    have : Flat (Limits.Sigma.map fun i => (P i).X.hom) :=
      P2MW.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap.solution @Flat.{u} _
        fun i => inferInstance
    rw [underlying_hom]
    exact (MorphismProperty.cancel_right_of_respectsIso @Flat.{u} _ _).mpr this
  lfp := by
    have : LocallyOfFinitePresentation (Limits.Sigma.map fun i => (P i).X.hom) :=
      P2MW.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap.solution
        @LocallyOfFinitePresentation.{u} _ fun i => inferInstance
    rw [underlying_hom]
    exact (MorphismProperty.cancel_right_of_respectsIso @LocallyOfFinitePresentation.{u} _ _).mpr
      this
  surjective := by
    have : Surjective (Limits.Sigma.map fun i => (P i).X.hom) :=
      P2MW.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap.solution @Surjective.{u} _
        fun i => inferInstance
    rw [underlying_hom]
    exact (MorphismProperty.cancel_right_of_respectsIso @Surjective.{u} _ _).mpr this
  isIso_leftSMul := by
    let _ : ModObj G.X (underlying p P) := modObj p P
    have : IsIso ((DisjointComponents.restriction p).map
        (ModObj.leftSMul G.X (underlying p P))) :=
      (isIso_pi_iff _).mpr fun i => isIso_map_leftSMul p P i
    exact (DisjointComponents.restrictionFullyFaithful p).isIso_of_isIso_map _

/-- The restriction of the assembled torsor to a component is the given torsor. -/
def componentHom (i : I) : FppfTorsor.Hom ((assemble p P).pullback (p i)) (P i) where
  iso := componentIso p P i
  equivariant g x := by
    let _ : ModObj G.X (underlying p P) := modObj p P
    have hγ : γ[((baseChange (p i)).obj G).X, ((assemble p P).pullback (p i)).X] =
        Functor.LaxMonoidal.μ (Over.pullback (p i)) G.X (underlying p P) ≫
          (Over.pullback (p i)).map (smul p P) := rfl
    rw [Hom.smul_def, Hom.smul_def, hγ, map_smul_component]
    simp only [smulComponent, transportedSmul, Functor.Monoidal.μ_δ_assoc]
    exact (lift_transported _ _ g x).trans
      (congrArg (fun t => lift t (x ≫ (componentIso p P i).hom) ≫
        γ[((baseChange (p i)).obj G).X, (P i).X]) (Category.comp_id g))

section Homs

variable {Q R : FppfTorsor G}

attribute [local instance] mappedModObj in
/-- An equivariance condition over `S` may be checked on the components. -/
theorem isModHom_of_components {X Y : Over S} [ModObj G.X X] [ModObj G.X Y] (f : X ⟶ Y)
    (h : ∀ i, (Functor.LaxMonoidal.μ (Over.pullback (p i)) G.X X ≫
        (Over.pullback (p i)).map γ[G.X, X]) ≫ (Over.pullback (p i)).map f =
      (Over.pullback (p i)).obj G.X ◁ (Over.pullback (p i)).map f ≫
        Functor.LaxMonoidal.μ (Over.pullback (p i)) G.X Y ≫
          (Over.pullback (p i)).map γ[G.X, Y]) :
    IsModHom G.X f := by
  constructor
  change γ[G.X, X] ≫ f = G.X ◁ f ≫ γ[G.X, Y]
  refine DisjointComponents.overHom_ext p fun i => ?_
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Category.assoc,
    Category.assoc, ← h i]
  simp

omit [IsIso (Sigma.desc p)] in
/-- The underlying isomorphism of a component equivariant isomorphism, as an isomorphism of
restrictions. -/
def componentIsoOf (b : ∀ i, FppfTorsor.Hom (Q.pullback (p i)) (R.pullback (p i))) (i : I) :
    (Over.pullback (p i)).obj Q.X ≅ (Over.pullback (p i)).obj R.X :=
  (b i).iso

/-- Equivariant isomorphisms between the restrictions of two torsors to the components
assemble to an equivariant isomorphism over `S`. -/
def assembleHom (b : ∀ i, FppfTorsor.Hom (Q.pullback (p i)) (R.pullback (p i))) :
    FppfTorsor.Hom Q R where
  iso := (DisjointComponents.restrictionFullyFaithful p).preimageIso
    (Pi.isoMk fun i => componentIsoOf p b i)
  equivariant g x := by
    have : IsModHom G.X (DisjointComponents.overHom p fun i => (componentIsoOf p b i).hom) :=
      isModHom_of_components p _ fun i => by
        rw [DisjointComponents.map_overHom]
        exact IsModHom.smul_hom (A := ((baseChange (p i)).obj G).X) (f := (b i).iso.hom)
    exact IsModHom.map_smul
      (DisjointComponents.overHom p fun i => (componentIsoOf p b i).hom) g x

theorem map_assembleHom (b : ∀ i, FppfTorsor.Hom (Q.pullback (p i)) (R.pullback (p i)))
    (i : I) : (Over.pullback (p i)).map (assembleHom p b).iso.hom = (b i).iso.hom :=
  DisjointComponents.map_overHom p _ i

end Homs

end Langlands.GroupScheme.Descent.DisjointTorsors
