import Langlands.Representation.Homological.RegularEvaluation
import Langlands.Representation.Homological.RegularResolution

/-! # Double dual evaluation on projective resolutions -/

noncomputable section
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped MonoidAlgebra
universe u v

namespace Langlands.SmoothRep

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Apply smooth regular Hom termwise once more to its derived functor.
The values are written in the opposite category to keep cochain indexing. -/
abbrev regularRHomDouble : (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ ⥤
    HomotopyCategory (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ (ComplexShape.up ℕ) :=
  (regularHom.{u,v} G).rightDerivedToHomotopyCategory ⋙
    (regularHom.{u,v} G).rightOp.mapHomotopyCategory (ComplexShape.up ℕ)

private def resolutionIdentityIso (C : Type*) [Category* C] [Abelian C]
    [HasInjectiveResolutions C] :
    (𝟭 C).rightDerivedToHomotopyCategory ≅ injectiveResolutions C :=
  NatIso.ofComponents (fun X => Iso.refl ((injectiveResolutions C).obj X))
    (fun f => (Category.comp_id ((injectiveResolutions C).map f)).trans (Category.id_comp _).symm)

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C] (F : C ⥤ D) (L : D ⥤ C) [F.Additive] [L.Additive]

private def doubleCompIso :
    F.rightDerivedToHomotopyCategory ⋙ L.mapHomotopyCategory (ComplexShape.up ℕ) ≅
    (F ⋙ L).rightDerivedToHomotopyCategory :=
  Functor.isoWhiskerLeft (injectiveResolutions _)
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ L)) (ComplexShape.up ℕ))

private def resolutionCounit (α : F ⋙ L ⟶ 𝟭 C) :
    F.rightDerivedToHomotopyCategory ⋙ L.mapHomotopyCategory (ComplexShape.up ℕ) ⟶
    injectiveResolutions C :=
  (doubleCompIso F L).hom ≫ α.rightDerivedToHomotopyCategory ≫ (resolutionIdentityIso C).hom

private theorem isIso_resolutionCounit (α : F ⋙ L ⟶ 𝟭 C)
    (β : F.rightDerivedToHomotopyCategory ⋙ L.mapHomotopyCategory (ComplexShape.up ℕ) ⟶
      injectiveResolutions C) (hβ : β = resolutionCounit F L α) {X : C}
    (I : InjectiveResolution X) (hI : ∀ n, IsIso (α.app (I.cocomplex.X n))) :
    IsIso (β.app X) := by
  subst β
  have : IsIso ((NatTrans.mapHomologicalComplex α _).app I.cocomplex) := by
    have : ∀ n, IsIso (((NatTrans.mapHomologicalComplex α _).app I.cocomplex).f n) := hI
    apply HomologicalComplex.Hom.isIso_of_components
  have : IsIso (α.rightDerivedToHomotopyCategory.app X) := by
    rw [I.rightDerivedToHomotopyCategory_app_eq α]
    infer_instance
  unfold resolutionCounit
  rw [NatTrans.comp_app, NatTrans.comp_app]
  infer_instance

end

/-- Evaluation on the resolution. The opposite-category arrow runs from
the double dual to the resolution, so the original arrow runs to the double dual. -/
def regularRHomEvaluation : regularRHomDouble.{u,v} G ⟶
    injectiveResolutions (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ :=
  resolutionCounit (regularHom.{u,v} G) (regularHom.{u,v} G).rightOp
    (regularHomAdjunction.{u,v} G).counit

private theorem isIso_regularHomCounit (p : RegularProjectiveDualityStatement.{u,v})
    (Y : (SmoothRep.{0,u,max u v} ℂ G)ᵒᵖ) [Injective Y]
    (h : Module.Finite ℂ[G] Y.unop.representation.asModule) :
    IsIso ((regularHomAdjunction.{u,v} G).counit.app Y) := by
  have := (p G Y.unop inferInstance h).2.2
  exact isIso_op ((regularEvaluation.{u,v} G).app Y.unop)

/-- Finite generation in every degree suffices for the evaluation isomorphism. -/
theorem isIso_regularRHomEvaluation_of_resolution (p : RegularProjectiveDualityStatement.{u,v})
    (X : SmoothRep.{0,u,max u v} ℂ G) (I : InjectiveResolution (op X))
    (hI : ∀ n, Module.Finite ℂ[G] (I.cocomplex.X n).unop.representation.asModule) :
    IsIso ((regularRHomEvaluation.{u,v} G).app (op X)) :=
  isIso_resolutionCounit (regularHom.{u,v} G) (regularHom.{u,v} G).rightOp
    (regularHomAdjunction.{u,v} G).counit (regularRHomEvaluation.{u,v} G) rfl I
      (fun n => isIso_regularHomCounit.{u,v} G p (I.cocomplex.X n) (hI n))

/-- Termwise biduality on a finite projective model gives biduality up to homotopy. -/
theorem isIso_regularRHomEvaluation (p : RegularProjectiveDualityStatement.{u,v})
    (X : SmoothRep.{0,u,max u v} ℂ G) (h : HasFiniteProjectiveModel X) :
    IsIso ((regularRHomEvaluation.{u,v} G).app (op X)) := by
  obtain ⟨I, _, hI, -⟩ := h
  exact isIso_regularRHomEvaluation_of_resolution G p X I hI

/-- A bounded model of finitely generated projectives is sent to another
such complex, representing regular RHom up to homotopy. -/
theorem exists_regularRHom_projective_model (p : RegularProjectiveDualityStatement.{u,v})
    (X : SmoothRep.{0,u,max u v} ℂ G) (h : HasFiniteProjectiveModel X) :
    ∃ (K : CochainComplex (SmoothRep.{0,u,max u v} ℂ G) ℕ) (d : ℕ),
      Nonempty ((regularRHom.{u,v} G).obj (op X) ≅ (HomotopyCategory.quotient _ _).obj K) ∧
      (∀ n, Projective (K.X n) ∧ Module.Finite ℂ[G] (K.X n).representation.asModule) ∧
      ∀ n, d < n → Limits.IsZero (K.X n) := by
  obtain ⟨I, d, hI, hd⟩ := h
  refine ⟨((regularHom.{u,v} G).mapHomologicalComplex _).obj I.cocomplex, d,
    ⟨I.isoRightDerivedToHomotopyCategoryObj (regularHom.{u,v} G)⟩, ?_, ?_⟩
  · intro n
    have hn := p G (I.cocomplex.X n).unop inferInstance (hI n)
    exact ⟨hn.1, hn.2.1⟩
  · exact fun n hn => (regularHom.{u,v} G).map_isZero (hd n hn)

end Langlands.SmoothRep
