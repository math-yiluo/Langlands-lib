import Langlands.Representation.Aubert.Connected.FamilyAdjunction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-! # The abelian structure on families of cuspidal Levi representations -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily.Connected

section
variable {I : Type*} (C : I → Type*) [∀ i, Category* (C i)] [∀ i, Abelian (C i)]

@[instance_reducible] private def pointwiseAddition : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

-- The index universe, the hom universe and the diagram universe may be different.
variable {J : Type} [SmallCategory J] [FinCategory J]

private def familyLimit (F : J ⥤ ∀ i, C i) : LimitCone F where
  cone := {
    pt := fun i => limit (F ⋙ Pi.eval C i)
    π := {
      app := fun j i => limit.π (F ⋙ Pi.eval C i) j
      naturality := fun _ _ f => funext fun i => (limit.cone (F ⋙ Pi.eval C i)).π.naturality f } }
  isLimit := {
    lift := fun s i => limit.lift (F ⋙ Pi.eval C i) ((Pi.eval C i).mapCone s)
    fac := fun s j => funext fun i => limit.lift_π ((Pi.eval C i).mapCone s) j
    uniq := fun s m w => funext fun i => (limit.isLimit (F ⋙ Pi.eval C i)).uniq
      ((Pi.eval C i).mapCone s) (m i) (fun j => congrFun (w j) i) }

private def familyColimit (F : J ⥤ ∀ i, C i) : ColimitCocone F where
  cocone := {
    pt := fun i => colimit (F ⋙ Pi.eval C i)
    «ι» := {
      app := fun j i => colimit.ι (F ⋙ Pi.eval C i) j
      naturality := fun _ _ f => funext fun i => (colimit.cocone (F ⋙ Pi.eval C i)).ι.naturality f } }
  isColimit := {
    desc := fun s i => colimit.desc (F ⋙ Pi.eval C i) ((Pi.eval C i).mapCocone s)
    fac := fun s j => funext fun i => colimit.ι_desc ((Pi.eval C i).mapCocone s) j
    uniq := fun s m w => funext fun i => (colimit.isColimit (F ⋙ Pi.eval C i)).uniq
      ((Pi.eval C i).mapCocone s) (m i) (fun j => congrFun (w j) i) }

private theorem evalLimits (i : I) : PreservesFiniteLimits (Pi.eval C i) where
  preservesFiniteLimits _ _ _ := ⟨fun {F} =>
    preservesLimit_of_preserves_limit_cone (familyLimit C F).isLimit
      (limit.isLimit (F ⋙ Pi.eval C i))⟩

private theorem evalColimits (i : I) : PreservesFiniteColimits (Pi.eval C i) where
  preservesFiniteColimits _ _ _ := ⟨fun {F} =>
    preservesColimit_of_preserves_colimit_cocone (familyColimit C F).isColimit
      (colimit.isColimit (F ⋙ Pi.eval C i))⟩

/-- The abelian structure on a dependent product, with pointwise addition of morphisms. -/
@[instance_reducible] def familyAbelian : Abelian (∀ i, C i) := by
  letI := pointwiseAddition C
  have : HasFiniteLimits (∀ i, C i) := ⟨fun _ _ _ => ⟨fun F => HasLimit.mk (familyLimit C F)⟩⟩
  have : HasFiniteColimits (∀ i, C i) := ⟨fun _ _ _ => ⟨fun F => HasColimit.mk (familyColimit C F)⟩⟩
  have : ∀ {X Y : ∀ i, C i} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    apply (isIso_pi_iff _).mpr
    intro i
    have := evalLimits C i
    have := evalColimits C i
    have : (Pi.eval C i).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    let e := Abelian.PreservesCoimageImageComparison.iso (Pi.eval C i) f
    exact (Arrow.isIso_iff_isIso_of_isIso e.hom).mpr inferInstance
  exact Abelian.ofCoimageImageComparisonIsIso

end
open GroupScheme SmoothRep Twisted FaceStage
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (t : ℕ)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

/-- All Levi coordinates at support size `t`, as an abelian category. -/
instance leviFamilyAbelian : Abelian (LeviFamily.{u,v} hG i ν hi hν t) :=
  familyAbelian (LeviRank.{u,v} hG i ν hi hν t)

instance leviEval_preservesFiniteLimits (K : Index i ν t) :
    PreservesFiniteLimits (Pi.eval (LeviRank.{u,v} hG i ν hi hν t) K) :=
  evalLimits _ K

instance leviEval_preservesFiniteColimits (K : Index i ν t) :
    PreservesFiniteColimits (Pi.eval (LeviRank.{u,v} hG i ν hi hν t) K) :=
  evalColimits _ K

instance leviEval_additive (K : Index i ν t) :
    (Pi.eval (LeviRank.{u,v} hG i ν hi hν t) K).Additive where
  map_add := by intros; rfl

instance inductionSum_additive : (inductionSum.{u,v} hG i ν hi hν t).Additive :=
  Functor.additive_of_preserves_binary_products _

instance oppositeInductionSum_additive : (oppositeInductionSum.{u,v} hG i ν hi hν t).Additive :=
  Functor.additive_of_preserves_binary_products _

instance jacquetFamily_additive : (jacquetFamily.{u,v} hG i ν hi hν t).Additive :=
  Functor.additive_of_preserves_binary_products _

instance oppositeJacquetFamily_additive : (oppositeJacquetFamily.{u,v} hG i ν hi hν t).Additive :=
  Functor.additive_of_preserves_binary_products _

end Langlands.Aubert.General.RationalPointFamily.Connected
