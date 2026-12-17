import Langlands.Ngo.Endoscopy.GroupTwist
import Langlands.Ngo.ToralTwistDilation

/-! # The group law on a twist of a group scheme -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v

variable {X : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor X D}

namespace TwistedSpace

/-- The action on a product, factor by factor. -/
@[simps]
def prodAction {Y Z : Over X} (a : D →* Aut Y) (b : D →* Aut Z) : D →* Aut (Y ⊗ Z) where
  toFun d := Aut.of (tensorIso (a d).asIso (b d).asIso)
  map_one' := by
    ext1
    ext1
    simp
  map_mul' d d' := by
    ext1
    ext1
    simp

/-- The product of two twisted spaces, with the product charts. -/
def prod {Y Z : Over X} {a : D →* Aut Y} {b : D →* Aut Z} (B : TwistedSpace ρ a)
    (C : TwistedSpace ρ b) : TwistedSpace ρ (prodAction a b) where
  bundle := B.bundle ⊗ C.bundle
  chart e :=
    { toFun x := lift (B.chart e (x ≫ fst _ _)) (C.chart e (x ≫ snd _ _))
      invFun y := lift ((B.chart e).symm (y ≫ fst _ _)) ((C.chart e).symm (y ≫ snd _ _))
      left_inv x := by ext <;> simp
      right_inv y := by ext <;> simp }
  naturality f e x := by ext <;> simp [B.naturality, C.naturality]
  changeFrame e d x := by ext <;> simp [B.changeFrame, C.changeFrame]

theorem prod_chart_lift {Y Z : Over X} {a : D →* Aut Y} {b : D →* Aut Z}
    (B : TwistedSpace ρ a) (C : TwistedSpace ρ b) {T : Over X} (e : ρ.F.obj (op T))
    (x : T ⟶ Y) (y : T ⟶ Z) :
    (B.prod C).chart e (lift x y) = lift (B.chart e x) (C.chart e y) := by
  change lift (B.chart e (lift x y ≫ fst _ _)) (C.chart e (lift x y ≫ snd _ _)) = _
  rw [lift_fst, lift_snd]

/-- A space with the trivial action, with the identity charts. -/
def trivial (ρ : EtaleRightTorsor X D) (V : Over X) : TwistedSpace ρ (1 : D →* Aut V) where
  bundle := V
  chart _ := Equiv.refl _
  naturality _ _ _ := rfl
  changeFrame _ _ x := (Category.comp_id x).symm

end TwistedSpace

namespace TwistedGroup

open TwistedSpace

variable (H : TwistMapStatement.{u,v}) {Y : GroupScheme X} {a : D →* Aut Y}
  (B : TwistedSpace ρ (spaceAction a))

theorem spaceAction_hom (d : D) :
    (spaceAction a d).asIso.hom = (a d).asIso.hom.hom.hom := rfl

theorem mul_equivariant (d : D) :
    (prodAction (spaceAction a) (spaceAction a) d).asIso.hom ≫ μ[Y.X] =
      μ[Y.X] ≫ (spaceAction a d).asIso.hom := by
  simp only [prodAction_apply_asIso, tensorIso_hom, spaceAction_hom]
  exact (IsMonHom.mul_hom _).symm

theorem one_equivariant (d : D) :
    ((1 : D →* Aut (𝟙_ (Over X))) d).asIso.hom ≫ η[Y.X] =
      η[Y.X] ≫ (spaceAction a d).asIso.hom := by
  simp only [MonoidHom.one_apply, Aut.one_asIso, Iso.refl_hom, Category.id_comp,
    spaceAction_hom]
  exact (IsMonHom.one_hom _).symm

theorem inv_equivariant (d : D) :
    (spaceAction a d).asIso.hom ≫ ι[Y.X] = ι[Y.X] ≫ (spaceAction a d).asIso.hom := by
  simp only [spaceAction_hom]
  rw [← Category.comp_id (a d).asIso.hom.hom.hom, ← Category.id_comp ι[Y.X]]
  change _ ≫ (𝟙 Y.X)⁻¹ = (𝟙 Y.X)⁻¹ ≫ _
  rw [GrpObj.comp_inv, GrpObj.inv_comp, Category.comp_id, Category.id_comp]

/-- The multiplication of the twist, descended from the multiplication of the group. -/
def lawMul : B.bundle ⊗ B.bundle ⟶ B.bundle :=
  (H (B.prod B) B μ[Y.X] mul_equivariant).choose

/-- The unit of the twist, descended from the unit of the group. -/
def lawOne : 𝟙_ (Over X) ⟶ B.bundle :=
  (H (TwistedSpace.trivial ρ (𝟙_ (Over X))) B η[Y.X] one_equivariant).choose

/-- The inverse of the twist, descended from the inverse of the group. -/
def lawInv : B.bundle ⟶ B.bundle :=
  (H B B ι[Y.X] inv_equivariant).choose

variable {T U : Over X}

theorem chart_lawMul (s : ρ.F.obj (op T)) (x y : T ⟶ Y.X) :
    lift (B.chart s x) (B.chart s y) ≫ lawMul H B = B.chart s (x * y) := by
  have h := (H (B.prod B) B μ[Y.X] mul_equivariant).choose_spec.1 s (lift x y)
  rw [prod_chart_lift] at h
  exact h

theorem chart_lawOne (s : ρ.F.obj (op T)) : toUnit T ≫ lawOne H B = B.chart s 1 :=
  (H (TwistedSpace.trivial ρ (𝟙_ (Over X))) B η[Y.X] one_equivariant).choose_spec.1 s
    (toUnit T)

theorem chart_lawInv (s : ρ.F.obj (op T)) (x : T ⟶ Y.X) :
    B.chart s x ≫ lawInv H B = B.chart s x⁻¹ :=
  (H B B ι[Y.X] inv_equivariant).choose_spec.1 s x

/-- Points of the twist, carrying the descended group law. -/
@[nolint unusedArguments]
def Points (_H : TwistMapStatement.{u,v}) (B : TwistedSpace ρ (spaceAction a)) (T : Over X) :
    Type u :=
  T ⟶ B.bundle

instance (T : Over X) : Mul (Points H B T) := ⟨fun p q => (lift p q ≫ lawMul H B : T ⟶ _)⟩
instance (T : Over X) : One (Points H B T) := ⟨(toUnit T ≫ lawOne H B : T ⟶ _)⟩
instance (T : Over X) : Inv (Points H B T) := ⟨fun p => (p ≫ lawInv H B : T ⟶ _)⟩

theorem points_mul_def (p q : Points H B T) :
    p * q = (lift p q ≫ lawMul H B : T ⟶ B.bundle) := rfl

theorem points_one_def : (1 : Points H B T) = (toUnit T ≫ lawOne H B : T ⟶ B.bundle) := rfl

theorem points_inv_def (p : Points H B T) : p⁻¹ = (p ≫ lawInv H B : T ⟶ B.bundle) := rfl

/-- Restriction of points along a morphism of tests. -/
def restrictPoint (g : U ⟶ T) (p : Points H B T) : Points H B U := (g ≫ p : U ⟶ B.bundle)

theorem restrict_mul (g : U ⟶ T) (p q : Points H B T) :
    restrictPoint H B g (p * q) = restrictPoint H B g p * restrictPoint H B g q := by
  let p' : T ⟶ B.bundle := p
  let q' : T ⟶ B.bundle := q
  change g ≫ lift p' q' ≫ lawMul H B = lift (g ≫ p') (g ≫ q') ≫ lawMul H B
  rw [← Category.assoc, comp_lift]

theorem restrict_one (g : U ⟶ T) : restrictPoint H B g 1 = 1 := by
  change g ≫ toUnit T ≫ lawOne H B = toUnit U ≫ lawOne H B
  rw [← Category.assoc, comp_toUnit]

theorem restrict_inv (g : U ⟶ T) (p : Points H B T) :
    restrictPoint H B g p⁻¹ = (restrictPoint H B g p)⁻¹ :=
  (Category.assoc _ _ _).symm

/-- In a frame, the chart identifies the group of points with the group of points of the
untwisted group. -/
def chartPoints (s : ρ.F.obj (op T)) (x : T ⟶ Y.X) : Points H B T := B.chart s x

theorem chartPoints_mul (s : ρ.F.obj (op T)) (x y : T ⟶ Y.X) :
    chartPoints H B s (x * y) = chartPoints H B s x * chartPoints H B s y :=
  (chart_lawMul H B s x y).symm

theorem chartPoints_one (s : ρ.F.obj (op T)) : chartPoints H B s 1 = 1 :=
  (chart_lawOne H B s).symm

theorem chartPoints_inv (s : ρ.F.obj (op T)) (x : T ⟶ Y.X) :
    chartPoints H B s x⁻¹ = (chartPoints H B s x)⁻¹ :=
  (chart_lawInv H B s x).symm

theorem chartPoints_surjective (s : ρ.F.obj (op T)) :
    Function.Surjective (chartPoints H B s) :=
  (B.chart s).surjective

/-- Points agree once they agree after restriction to every test admitting a frame. -/
theorem points_ext {p q : Points H B T}
    (h : ∀ {U : Over X} (g : U ⟶ T), ρ.F.obj (op U) → restrictPoint H B g p = restrictPoint H B g q) :
    p = q :=
  ρ.hom_ext (p := (p : T ⟶ B.bundle)) (q := q) fun g s => h g s

instance (T : Over X) : Group (Points H B T) where
  mul_assoc p q r := by
    apply points_ext
    intro U g s
    simp only [restrict_mul]
    obtain ⟨x, hx⟩ := chartPoints_surjective H B s (restrictPoint H B g p)
    obtain ⟨y, hy⟩ := chartPoints_surjective H B s (restrictPoint H B g q)
    obtain ⟨z, hz⟩ := chartPoints_surjective H B s (restrictPoint H B g r)
    rw [← hx, ← hy, ← hz, ← chartPoints_mul, ← chartPoints_mul, ← chartPoints_mul,
      ← chartPoints_mul, mul_assoc]
  one_mul p := by
    apply points_ext
    intro U g s
    simp only [restrict_mul, restrict_one]
    obtain ⟨x, hx⟩ := chartPoints_surjective H B s (restrictPoint H B g p)
    rw [← hx, ← chartPoints_one H B s, ← chartPoints_mul, one_mul]
  mul_one p := by
    apply points_ext
    intro U g s
    simp only [restrict_mul, restrict_one]
    obtain ⟨x, hx⟩ := chartPoints_surjective H B s (restrictPoint H B g p)
    rw [← hx, ← chartPoints_one H B s, ← chartPoints_mul, mul_one]
  inv_mul_cancel p := by
    apply points_ext
    intro U g s
    simp only [restrict_mul, restrict_one, restrict_inv]
    obtain ⟨x, hx⟩ := chartPoints_surjective H B s (restrictPoint H B g p)
    rw [← hx, ← chartPoints_inv, ← chartPoints_mul, inv_mul_cancel, chartPoints_one]

/-- The presheaf of groups of points of the twist. -/
def pointsFunctor : (Over X)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Points H B T.unop)
  map f := GrpCat.ofHom
    { toFun := restrictPoint H B f.unop
      map_one' := restrict_one H B f.unop
      map_mul' := restrict_mul H B f.unop }
  map_id _ := by
    ext p
    exact Category.id_comp (p : _ ⟶ B.bundle)
  map_comp _ _ := by
    ext p
    exact Category.assoc _ _ (p : _ ⟶ B.bundle)

/-- The twist represents its presheaf of points. -/
def pointsRepresentableBy : (pointsFunctor H B ⋙ forget GrpCat).RepresentableBy B.bundle where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- The descended group structure on the twist. -/
abbrev lawGrpObj : GrpObj B.bundle :=
  GrpObj.ofRepresentableBy B.bundle (pointsFunctor H B) (pointsRepresentableBy H B)

theorem lawGrpObj_mul (p q : T ⟶ B.bundle) :
    @HMul.hMul _ _ _ (@instHMul _ (@Monoid.toMulOneClass _
      (@Hom.monoid _ _ _ _ _ (lawGrpObj H B).toMonObj)).toMul) p q =
      lift p q ≫ lawMul H B := by
  change lift p q ≫ (lift (fst _ _) (snd _ _) ≫ lawMul H B) = _
  rw [← Category.assoc, comp_lift, lift_fst, lift_snd]

end TwistedGroup

open TwistedGroup in
/-- The group law descends to every twist of the underlying space of a group scheme. -/
theorem groupTwist : GroupTwistStatement.{u,v} := by
  intro H X D _ ρ Y a B
  refine ⟨lawGrpObj H B, fun {T} e x y => ?_⟩
  rw [lawGrpObj_mul, chart_lawMul]

end Langlands.Ngo
