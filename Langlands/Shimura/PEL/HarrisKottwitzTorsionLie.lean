import Langlands.AbelianScheme.PDivisibleGroupTangent
import Langlands.AbelianScheme.KernelLieSections
import Langlands.AlgebraicGeometry.Picard.StalkTangentNaturality

/-! # Lie sections and characteristic torsion -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Scheme Langlands.Scheme.SectionPoint
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

namespace Langlands.Shimura.PEL.KottwitzPointCount
variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)

private def sectionPoint (X : Over S) (e : Over.mk (𝟙 _) ⟶ X) :
    tangentSpaceAtPoint X e ≃ {t : Spec (.of (DualNumber k)) ⟶ X.left //
      IsTangentVectorAt X.hom e.left t} := by
  let := stalkAlgebraOver X.hom (e.left (IsLocalRing.closedPoint k))
  let := (rationalStalkAugmentation X.hom e.left (Over.w e)).toRingHom.toAlgebra
  exact (tangentSpaceAtPointDerivationEquiv X e).toEquiv.trans
    (rationalStalkDerivationTangentEquiv X.hom e.left (Over.w e))

private theorem sectionPoint_map {X Y : Over S} (f : X ⟶ Y)
    (e : Over.mk (𝟙 _) ⟶ X) (d : Over.mk (𝟙 _) ⟶ Y) (w : e ≫ f = d)
    (v : tangentSpaceAtPoint X e) :
    (sectionPoint Y d ((Langlands.Scheme.Modules.dualMap
      (sectionCotangentMap f e d (by rw [← w]; rfl))).app ⊤ v)).val =
      (sectionPoint X e v).val ≫ f.left := by
  subst d
  let z := e.left (IsLocalRing.closedPoint k)
  let := stalkAlgebraOver X.hom z
  let := stalkAlgebraOver Y.hom (f.left z)
  let := (rationalStalkAugmentation X.hom e.left (Over.w e)).toRingHom.toAlgebra
  let := stalkAlgebraOver Y.hom ((e ≫ f).left (IsLocalRing.closedPoint k))
  let := (rationalStalkAugmentation Y.hom (e ≫ f).left (Over.w (e ≫ f))).toRingHom.toAlgebra
  let g := derivationDualNumberLift (rationalStalkAugmentation X.hom e.left (Over.w e))
    (tangentSpaceAtPointDerivationEquiv X e v)
  let a := stalkMapAlgHomOver X.hom Y.hom f.left f.w z
  let v' : tangentSpaceAtPoint Y (e ≫ f) := (Langlands.Scheme.Modules.dualMap
    (sectionCotangentMap f e (e ≫ f) rfl)).app ⊤ v
  let g' := derivationDualNumberLift (rationalStalkAugmentation Y.hom (e ≫ f).left (Over.w (e ≫ f)))
    (tangentSpaceAtPointDerivationEquiv Y (e ≫ f) v')
  have he : g' = g.comp a := by
    apply AlgHom.ext
    intro b
    apply TrivSqZeroExt.ext
    · exact DFunLike.congr_fun
        (rationalStalkAugmentation_comp_stalkMapAlgHomOver X.hom Y.hom f.left f.w e.left e.w).symm b
    · obtain ⟨U, hU, c, rfl⟩ := Y.left.presheaf.exists_germ_eq b
      change tangentSpaceAtPointDerivationEquiv Y (e ≫ f) v' (Y.left.presheaf.germ U _ hU c) =
        tangentSpaceAtPointDerivationEquiv X e v (a.toRingHom (Y.left.presheaf.germ U _ hU c))
      rw [show a.toRingHom = (f.left.stalkMap z).hom from
        stalkMapAlgHomOver_toRingHom X.hom Y.hom f.left f.w z]
      refine (tangentSpaceAtPointDerivationEquiv_dualMap f e (e ≫ f) rfl v U hU c hU).trans ?_
      exact congrArg (tangentSpaceAtPointDerivationEquiv X e v)
        (f.left.germ_stalkMap_apply U z hU c).symm
  change Spec.map (CommRingCat.ofHom g'.toRingHom) ≫ Y.left.fromSpecStalk (f.left z) = _
  rw [he]
  exact spec_stalkMapAlgHomOver_comp X.hom Y.hom f.left f.w z g

variable (G : GroupScheme (Spec (CommRingCat.of k)))
private theorem one_identity : (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ G.X).left = G.identitySection := by
  simp only [CategoryTheory.Hom.one_def, Over.comp_left]
  exact Category.id_comp G.identitySection

private def sectionsTangent : Γ(G.Lie, ⊤) ≃ tangentSpaceAtPoint G.X
    (Over.homMk G.identitySection G.identitySection_comp) := Equiv.refl _

/-- Global Lie sections identify with the identity kernel on dual numbers. -/
def lieSectionsKernel : Γ(G.Lie, ⊤) ≃ lieKernel G k := by
  let e : Over.mk (𝟙 (Spec (.of k))) ⟶ G.X := Over.homMk G.identitySection G.identitySection_comp
  refine (sectionsTangent G).trans ?_
  refine (sectionPoint G.X e).trans ((Equiv.subtypeEquivProp ?_).trans
    (Lie.kernelTangentEquiv G).symm)
  exact congrArg (fun x => fun t => IsTangentVectorAt G.X.hom x t) (one_identity G).symm

theorem lieSectionsKernel_map {G H : GroupScheme S} (f : G ⟶ H) (v : Γ(G.Lie, ⊤)) :
    lieSectionsKernel H ((GroupScheme.lieMap f).app ⊤ v) =
      Lie.targetMap f k (lieSectionsKernel G v) := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  exact sectionPoint_map f.hom.hom (Over.homMk G.identitySection G.identitySection_comp)
    (Over.homMk H.identitySection H.identitySection_comp)
    (Over.OverMorphism.ext (identitySection_naturality f)) v

theorem torsion_lieMap_bijective (p : ℕ) [CharP k p] [IsCommMonObj G.X] :
    Function.Bijective ((GroupScheme.lieMap (torsionι G (p : ℤ))).app ⊤) := by
  have h : (fun v => lieSectionsKernel G ((GroupScheme.lieMap (torsionι G (p : ℤ))).app ⊤ v)) =
      fun v => torsionLieKernelEquiv p G (lieSectionsKernel _ v) :=
    funext (lieSectionsKernel_map _)
  rw [← Equiv.comp_bijective _ (lieSectionsKernel G)]
  change Function.Bijective (fun v => lieSectionsKernel G ((GroupScheme.lieMap (torsionι G (p : ℤ))).app ⊤ v))
  rw [h]
  exact (torsionLieKernelEquiv p G).bijective.comp (lieSectionsKernel _).bijective

end Langlands.Shimura.PEL.KottwitzPointCount
