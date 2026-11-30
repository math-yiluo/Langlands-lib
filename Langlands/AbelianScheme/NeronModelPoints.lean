import Langlands.AbelianScheme.NeronModelFromScheme
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction

/-! # Integral points of a Néron model are the rational points of its generic fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

variable {S : Scheme.{u}}

/-- Precomposition with a morphism of test objects, as a homomorphism of point groups. -/
def precompPoints {T₁ T₂ : Over S} (a : T₁ ⟶ T₂) (G : Grp (Over S)) :
    (T₂ ⟶ G.X) →* (T₁ ⟶ G.X) where
  toFun x := a ≫ x
  map_one' := MonObj.comp_one _
  map_mul' x y := MonObj.comp_mul _ x y

@[simp]
lemma precompPoints_apply {T₁ T₂ : Over S} (a : T₁ ⟶ T₂) (G : Grp (Over S)) (x : T₂ ⟶ G.X) :
    precompPoints a G x = a ≫ x := rfl

/-- Postcomposition with a homomorphism of group schemes, as a homomorphism of point
groups. -/
def postcompPoints (T : Over S) {G H : Grp (Over S)} (f : G ⟶ H) :
    (T ⟶ G.X) →* (T ⟶ H.X) where
  toFun x := x ≫ f.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' x y := MonObj.mul_comp x y _

@[simp]
lemma postcompPoints_apply (T : Over S) {G H : Grp (Over S)} (f : G ⟶ H) (x : T ⟶ G.X) :
    postcompPoints T f x = x ≫ f.hom.hom := rfl

/-- Postcomposition with an isomorphism of group schemes is bijective on points. -/
lemma postcompPoints_bijective (T : Over S) {G H : Grp (Over S)} (e : G ≅ H) :
    Function.Bijective (postcompPoints T e.hom) := by
  let e' : G.X ≅ H.X := (Grp.forget (Over S)).mapIso e
  refine ⟨fun x y h => (cancel_mono e'.hom).mp h, fun y => ⟨y ≫ e'.inv, ?_⟩⟩
  change (y ≫ e'.inv) ≫ e'.hom = y
  simp

end Langlands.GroupScheme

namespace Langlands.AbelianScheme.NeronModel

open NeronModelInfra GroupScheme

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {A : AbelianScheme (Spec (CommRingCat.of L))} (N : NeronModel W L A)

/-- The generic point of `Spec W` over `Spec W`, mapped to the terminal object. -/
def genericBase :
    (Over.map (specGenericFibreInclusion W L)).obj (Over.mk (𝟙 (Spec (CommRingCat.of L)))) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of W))) :=
  Over.homMk (specGenericFibreInclusion W L) (by simp)

/-- Restriction of integral points of the Néron model to the generic fibre, followed by the
generic identification. -/
def genericPointsHom :
    (Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X) →*
      (Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ A.toGrp.X) :=
  (postcompPoints _ (CommGroupScheme.groupIso N.genericIso).inv).comp
    ((baseChangePointsEquiv (specGenericFibreInclusion W L) N.group.toGrp
      (Over.mk (𝟙 (Spec (CommRingCat.of L))))).symm.toMonoidHom.comp
      (precompPoints (genericBase (W := W) (L := L)) N.group.toGrp))

/-- **Néron mapping property on points.** Every rational point of the abelian variety
extends uniquely to an integral point of its Néron model. -/
theorem genericPointsHom_bijective : Function.Bijective N.genericPointsHom := by
  let b := specGenericFibreInclusion W L
  let F := Over.pullback b
  let T := Over.mk (𝟙 (Spec (CommRingCat.of L)))
  let adj := Over.mapPullbackAdj b
  have hF : Function.Bijective (F.map : (Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X) → _) :=
    neron_genericFibreMap_bijective (Over.mk (𝟙 _)) N.group.X (by
      change Smooth (𝟙 _)
      infer_instance) N.property
  let a : T ⟶ F.obj (Over.mk (𝟙 (Spec (CommRingCat.of W)))) :=
    adj.unit.app T ≫ F.map (genericBase (W := W) (L := L))
  have ha : IsIso a :=
    isIso_of_isTerminal Over.mkIdTerminal (Over.mkIdTerminal.isTerminalObj F _) a
  have hmid : Function.Bijective (fun x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X =>
      (baseChangePointsEquiv b N.group.toGrp T).symm (genericBase ≫ x)) := by
    have e : (fun x : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X =>
        (baseChangePointsEquiv b N.group.toGrp T).symm (genericBase ≫ x)) =
        (fun y => a ≫ y) ∘ F.map := by
      funext x
      change adj.homEquiv T N.group.X (genericBase ≫ x) = a ≫ F.map x
      rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    rw [e]
    refine Function.Bijective.comp ⟨fun y z h => (cancel_epi a).mp h, fun y => ⟨inv a ≫ y, ?_⟩⟩ hF
    simp
  exact (postcompPoints_bijective _ (CommGroupScheme.groupIso N.genericIso).symm).comp hmid

end Langlands.AbelianScheme.NeronModel
