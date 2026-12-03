import Langlands.AlgebraicGeometry.Picard.TangentSpaceStalkDerivation
import Langlands.AlgebraicGeometry.RelativeDifferentialsMaps

/-! # Naturality of tangent modules at sections and stalk point derivations -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Opposite

namespace Langlands.Scheme.SectionPoint

/-- Pullback along a composite is adjoint to pushforward along it, compatibly with the two
separate adjunctions. -/
theorem homEquiv_pullbackComp_inv {T X Y : AlgebraicGeometry.Scheme.{u}} (g : T ⟶ X) (f : X ⟶ Y)
    (M : Y.Modules) (N : T.Modules) (ψ : (pullback g).obj ((pullback f).obj M) ⟶ N) :
    (pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _ ((pullbackComp g f).inv.app M ≫ ψ) =
      (pullbackPushforwardAdjunction f).homEquiv _ _
          ((pullbackPushforwardAdjunction g).homEquiv _ _ ψ) ≫
        (pushforwardComp g f).hom.app N := by
  have h := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g))
    (pullbackPushforwardAdjunction (g ≫ f)) (pullbackComp g f).inv M
  rw [conjugateEquiv_pullbackComp_inv] at h
  have h2 : ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g)).homEquiv
      _ _ ψ = (pullbackPushforwardAdjunction f).homEquiv _ _
        ((pullbackPushforwardAdjunction g).homEquiv _ _ ψ) := by
    rw [Adjunction.comp_homEquiv]
    rfl
  rw [← h2, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, ← h]
  simp only [Category.assoc]
  congr 1

/-- Restriction of local morphisms to the top open turns the dual map into precomposition. -/
theorem localHomTopEquiv_dualMap {S : AlgebraicGeometry.Scheme.{u}} {M N : S.Modules}
    (φ : M ⟶ N) (t : Γ(Langlands.Scheme.Modules.dual N, ⊤)) :
    Modules.localHomTopEquiv M (Langlands.SchemeModule.structureModule S)
        ((Langlands.Scheme.Modules.dualMap φ).app ⊤ t) =
      φ ≫ Modules.localHomTopEquiv N (Langlands.SchemeModule.structureModule S) t := by
  rw [Langlands.Scheme.Modules.dualMap_app]
  rfl

variable {S : AlgebraicGeometry.Scheme.{u}} {X Y : Over S}

/-- The cotangent map at compatible sections induced by a morphism of schemes over `S`: the
pullback of the relative differentials map along the section, composed with the pullback
comparison isomorphisms. -/
def sectionCotangentMap (f : X ⟶ Y) (eX : Over.mk (𝟙 S) ⟶ X) (eY : Over.mk (𝟙 S) ⟶ Y)
    (w : eX.left ≫ f.left = eY.left) : cotangentAtSection Y eY ⟶ cotangentAtSection X eX :=
  ((pullbackCongr w).symm ≪≫ (pullbackComp eX.left f.left).symm).hom.app
      (relativeDifferentials Y.hom) ≫
    (pullback eX.left).map (relativeDifferentialsMap f.left (Over.w f))

/-- The adjoint of the dual cotangent map applied to a tangent section. -/
theorem tangentAdjoint_dualMap (f : X ⟶ Y) (eX : Over.mk (𝟙 S) ⟶ X)
    (w : eX.left ≫ f.left = (eX ≫ f).left) (t : Γ(tangentAtSection X eX, ⊤)) :
    tangentAdjoint Y (eX ≫ f)
        ((Langlands.Scheme.Modules.dualMap (sectionCotangentMap f eX (eX ≫ f) w)).app ⊤ t) =
      (pullbackPushforwardAdjunction f.left).homEquiv _ _
          (relativeDifferentialsMap f.left (Over.w f)) ≫
        (pushforward f.left).map (tangentAdjoint X eX t) ≫
          (pushforwardComp eX.left f.left).hom.app _ := by
  have hc : (pullbackCongr w).inv.app (relativeDifferentials Y.hom) = 𝟙 _ := rfl
  unfold tangentAdjoint
  erw [localHomTopEquiv_dualMap (sectionCotangentMap f eX (eX ≫ f) w) t]
  unfold sectionCotangentMap
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, NatTrans.comp_app, hc]
  erw [Category.id_comp]
  rw [Category.assoc]
  erw [homEquiv_pullbackComp_inv]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Category.assoc]
  rfl

/-- The derivation attached to the image of a tangent section under the dual cotangent map
evaluates a local function by evaluating its pullback. -/
theorem tangentEval_dualMap (f : X ⟶ Y) (eX : Over.mk (𝟙 S) ⟶ X)
    (w : eX.left ≫ f.left = (eX ≫ f).left) (t : Γ(tangentAtSection X eX, ⊤))
    (V : Y.left.Opens) (b : Γ(Y.left, V)) :
    tangentEval Y (eX ≫ f)
        ((Langlands.Scheme.Modules.dualMap (sectionCotangentMap f eX (eX ≫ f) w)).app ⊤ t)
        V b =
      tangentEval X eX t (f.left ⁻¹ᵁ V) (f.left.app V b) := by
  unfold tangentEval
  rw [tangentAdjoint_dualMap]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    pushforwardComp_hom_app_app, pushforward_map_app]
  rw [relativeDifferentialsMap_adjoint_app]
  rfl

end Langlands.Scheme.SectionPoint

namespace Langlands.AlgebraicGeometry.Picard

open Langlands.Scheme.SectionPoint

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The tangent map of a morphism at compatible rational points corresponds to precomposition
of stalk derivations with the stalk map. -/
theorem tangentSpaceAtPointDerivationEquiv_dualMap (f : X ⟶ Y)
    (eX : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (eY : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y) (w : eX ≫ f = eY)
    (t : Langlands.Scheme.tangentSpaceAtPoint X eX) (V : Y.left.Opens)
    (hV : eY.left (IsLocalRing.closedPoint k) ∈ V) (b : Γ(Y.left, V))
    (hV' : eX.left (IsLocalRing.closedPoint k) ∈ f.left ⁻¹ᵁ V) :
    tangentSpaceAtPointDerivationEquiv Y eY
        ((Langlands.Scheme.Modules.dualMap (sectionCotangentMap f eX eY
          (by rw [← w]; rfl))).app ⊤ t)
        (Y.left.presheaf.germ V _ hV b) =
      tangentSpaceAtPointDerivationEquiv X eX t
        (X.left.presheaf.germ (f.left ⁻¹ᵁ V) _ hV' (f.left.app V b)) := by
  subst w
  rw [tangentSpaceAtPointDerivationEquiv_germ, tangentSpaceAtPointDerivationEquiv_germ]
  have h := tangentEval_dualMap f eX rfl t V b
  exact congrArg (fun z => closedStalkEquiv (k := k)
    ((Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.presheaf.germ ((eX ≫ f).left ⁻¹ᵁ V) basePoint
      ((eX ≫ f).left.mem_preimage.2 hV) (sectionEquiv (eX ≫ f).left V z))) h

end Langlands.AlgebraicGeometry.Picard
