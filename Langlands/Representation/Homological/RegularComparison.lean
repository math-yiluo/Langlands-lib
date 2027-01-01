import Langlands.Representation.Homological.RegularExt
import Langlands.Representation.Homological.RegularResolution
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Comparing smooth and unrestricted regular Hom on resolutions -/

noncomputable section
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped MonoidAlgebra
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.GroupAction
universe u v

namespace Langlands.SmoothRep

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

instance regularHomRep_additive : (regularHomRep.{u,v} G).Additive where
  map_add {X Y f g} := by
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext ?_
    apply LinearMap.ext
    intro (t : X.unop.representation.IntertwiningMap leftTests)
    refine Representation.IntertwiningMap.ext ?_
    exact LinearMap.ext fun x => map_add t (hom f.unop x) (hom g.unop x)

/-- Inclusion into all left intertwiners, equivariant for the remaining action. -/
def regularHomInclusion : regularHom.{u,v} G ⋙ toRep ⟶ regularHomRep.{u,v} G :=
  Functor.whiskerLeft (regularHomRep.{u,v} G) (toRepSmoothPartAdjunction ℂ G).counit

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- All regular intertwiners out of a finite-type representation are smooth. -/
theorem isSmooth_regularHomAction (X : SmoothRep.{0,u,v} ℂ G)
    (h : Module.Finite ℂ[G] X.representation.asModule) :
    IsSmooth (V := X.representation.IntertwiningMap leftTests) (regularHomAction X) := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp h
  intro t
  let f := fun x => t (X.representation.asModuleEquiv x)
  obtain ⟨K, -, -, hK⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G (s.image f) ⊤
  refine ⟨K, ?_⟩
  intro k
  apply (Representation.IntertwiningMap.equivLinearMapAsModule _ _).injective
  apply LinearMap.ext_on hs
  intro x hx
  change rightTests (k : G) (f x) = f x
  apply Hecke.TestFunction.ext
  intro g
  rw [rightTests_apply]
  exact (hK (f x) (Finset.mem_image_of_mem f hx)).2 k g

theorem isIso_regularHomInclusion (X : SmoothRep.{0,u,max u v} ℂ G)
    (h : Module.Finite ℂ[G] X.representation.asModule) :
    IsIso ((regularHomInclusion.{u,v} G).app (op X)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  refine ⟨fun _ _ h' => Subtype.ext h', ?_⟩
  intro t
  exact ⟨⟨t, isSmooth_regularHomAction G X h t⟩, rfl⟩

/-- RHom computed using all intertwiners on the same smooth projective resolutions. -/
def regularRHomRep : (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ ⥤
    HomotopyCategory (Rep.{max u v} ℂ G) (ComplexShape.up ℕ) :=
  (regularHomRep.{u,v} G).rightDerivedToHomotopyCategory

/-- Forgetting smoothness after deriving agrees with deriving after forgetting it. -/
def regularRHomForgetIso :
    regularRHom.{u,v} G ⋙ toRep.mapHomotopyCategory (ComplexShape.up ℕ) ≅
      (regularHom.{u,v} G ⋙ toRep).rightDerivedToHomotopyCategory :=
  Functor.isoWhiskerLeft (injectiveResolutions _) (Functor.mapHomotopyCategoryCompIso
    (Iso.refl (regularHom.{u,v} G ⋙ toRep)) (ComplexShape.up ℕ))

/-- Comparison of smooth RHom with the unrestricted cochain calculation. -/
def regularRHomComparison :
    regularRHom.{u,v} G ⋙ toRep.mapHomotopyCategory (ComplexShape.up ℕ) ⟶
      regularRHomRep.{u,v} G :=
  (regularRHomForgetIso.{u,v} G).hom ≫ (regularHomInclusion.{u,v} G).rightDerivedToHomotopyCategory

/-- A resolution with finite-type terms suffices, even without boundedness. -/
theorem isIso_regularRHomComparison_of_resolution (X : SmoothRep.{0,u,max u v} ℂ G)
    (I : InjectiveResolution (op X))
    (hI : ∀ n, Module.Finite ℂ[G] (I.cocomplex.X n).unop.representation.asModule) :
    IsIso ((regularRHomComparison.{u,v} G).app (op X)) := by
  let α := regularHomInclusion.{u,v} G
  have : IsIso ((NatTrans.mapHomologicalComplex α _).app I.cocomplex) := by
    have : ∀ n, IsIso (((NatTrans.mapHomologicalComplex α _).app I.cocomplex).f n) :=
      fun n => isIso_regularHomInclusion.{u,v} G (I.cocomplex.X n).unop (hI n)
    apply HomologicalComplex.Hom.isIso_of_components
  have : IsIso (α.rightDerivedToHomotopyCategory.app (op X)) := by
    rw [I.rightDerivedToHomotopyCategory_app_eq α]
    infer_instance
  change IsIso ((regularRHomForgetIso.{u,v} G).hom.app (op X) ≫
    α.rightDerivedToHomotopyCategory.app (op X))
  infer_instance

/-- A finite projective model makes the comparison an isomorphism. -/
theorem isIso_regularRHomComparison (X : SmoothRep.{0,u,max u v} ℂ G)
    (h : HasFiniteProjectiveModel X) : IsIso ((regularRHomComparison.{u,v} G).app (op X)) := by
  obtain ⟨I, _, hI, -⟩ := h
  exact isIso_regularRHomComparison_of_resolution.{u,v} G X I hI

/-- On inputs with finite projective models, compute smooth RHom after inclusion
in algebraic representations by all intertwiners on *any* projective resolution. -/
def regularRHomModelIso (X : SmoothRep.{0,u,max u v} ℂ G) (h : HasFiniteProjectiveModel X)
    (I : InjectiveResolution (op X)) :
    (regularRHom.{u,v} G ⋙ toRep.mapHomotopyCategory (ComplexShape.up ℕ)).obj (op X) ≅
      ((regularHomRep.{u,v} G).mapHomologicalComplex _ ⋙ HomotopyCategory.quotient _ _).obj
        I.cocomplex :=
  have := isIso_regularRHomComparison.{u,v} G X h
  asIso ((regularRHomComparison.{u,v} G).app (op X)) ≪≫
    I.isoRightDerivedToHomotopyCategoryObj (regularHomRep.{u,v} G)

theorem regularRHomModelIso_naturality {X Y : SmoothRep.{0,u,max u v} ℂ G} (f : X ⟶ Y)
    (hX : HasFiniteProjectiveModel X) (hY : HasFiniteProjectiveModel Y)
    (I : InjectiveResolution (op X)) (J : InjectiveResolution (op Y))
    (φ : J.cocomplex ⟶ I.cocomplex) (comm : J.ι.f 0 ≫ φ.f 0 = f.op ≫ I.ι.f 0) :
    (regularRHom.{u,v} G ⋙ toRep.mapHomotopyCategory (ComplexShape.up ℕ)).map f.op ≫
      (regularRHomModelIso.{u,v} G X hX I).hom =
    (regularRHomModelIso.{u,v} G Y hY J).hom ≫
      ((regularHomRep.{u,v} G).mapHomologicalComplex _ ⋙ HomotopyCategory.quotient _ _).map φ := by
  unfold regularRHomModelIso
  rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, Category.assoc]
  erw [← InjectiveResolution.isoRightDerivedToHomotopyCategoryObj_hom_naturality
    f.op J I φ comm (regularHomRep.{u,v} G)]
  exact (regularRHomComparison.{u,v} G).naturality_assoc f.op _

end Langlands.SmoothRep
