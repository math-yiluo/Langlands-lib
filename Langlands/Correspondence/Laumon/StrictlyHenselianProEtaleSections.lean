import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.StrictlyHenselianStalk
import WeilConjectures.SixFunctors.ProEtale.Comparison.ForgetUpperStarMonoidal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.Scalars
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.DisjointUnion
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology
import WeilConjectures.Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import WeilConjectures.Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Terminal sections at a strictly henselian closed point

The unit of the pro-étale pullback and direct image adjunction along a geometric closed point of
a strictly henselian local scheme is an isomorphism on sections over the terminal object,
including sections with the action of a condensed coefficient ring.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonObj Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace Langlands.Henniart.Laumon

section AbelianSections

variable {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
  {F : Type u} [Field F] [IsAlgClosed F] (s : Spec (.of F) ⟶ Spec (.of A))
  (hs : s (IsLocalRing.closedPoint F) = IsLocalRing.closedPoint A)

include hs

set_option backward.isDefEq.respectTransparency.types false in
private theorem isIso_terminalSectionsModule_unit
    {R : Type (u + 1)} [Ring R]
    (P : Sheaf (Scheme.ProEt.topology (Spec (.of A))) (ModuleCat.{u + 1} R)) :
    IsIso (((ProEtale.upperStarLowerStarAdjunction _ s).unit.app P).hom.app
      (op (Scheme.ProEt.mk (𝟙 (Spec (.of A)))))) := by
  let j := overPullbackObjMkIdIso s
  let t := terminalPoint s
  have ht : t = j.inv := ((Scheme.ProEt.isTerminalMkId _).ofIso j.symm).hom_ext _ _
  have hIsoT : IsIso t := by rw [ht]; infer_instance
  have hg : IsIso (germ _ s P t) := (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_germ_of_isStrictlyHenselianLocalRing s P hs)
  let B := (ProEtale.upperStar (ModuleCat.{u + 1} R) s).obj P
  let e := B.obj.map t.op ≫
    (Sheaf.ΓNatIsoSheafSections _ _ (Scheme.ProEt.isTerminalMkId _)).inv.app B
  have hIsoE : IsIso e := inferInstance
  have hcomp : IsIso (((ProEtale.upperStarLowerStarAdjunction _ s).unit.app P).hom.app
      (op (Scheme.ProEt.mk (𝟙 _))) ≫ e) := hg
  exact (isIso_comp_right_iff _ e).1 hcomp

/-- At a geometric point over the closed point of the spectrum of a strictly henselian local
ring, the unit of pullback and direct image on abelian pro-étale sheaves is an isomorphism on the
sections over the terminal object. -/
theorem isIso_terminalSectionsAbelian_unit
    (P : Sheaf (Scheme.ProEt.topology (Spec (.of A))) Ab.{u + 1}) :
    IsIso (((ProEtale.upperStarLowerStarAdjunction _ s).unit.app P).hom.app
      (op (Scheme.ProEt.mk (𝟙 (Spec (.of A)))))) := by
  let R := ULift.{u + 1} ℤ
  let U := forget₂ (ModuleCat.{u + 1} R) Ab.{u + 1}
  let Φ := sheafCompose (Scheme.ProEt.topology (Spec (.of A))) U
  have : Φ.IsEquivalence := isEquivalence_sheafCompose_of_isEquivalence _ _
  let N := Φ.inv.obj P
  let e : Φ.obj N ≅ P := Φ.asEquivalence.counitIso.app P
  let ev := (sheafSections (Scheme.ProEt.topology (Spec (.of A))) Ab.{u + 1}).obj
    (op (Scheme.ProEt.mk (𝟙 (Spec (.of A)))))
  let adj := ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} s
  have hN : IsIso (ev.map (adj.unit.app (Φ.obj N))) := by
    let c := (ProEtale.lowerStar Ab.{u + 1} s).map
      ((sheafComposeForget₂CompUpperStarIso R s).hom.app N)
    refine (isIso_comp_right_iff _ (ev.map c)).1 ?_
    rw [← ev.map_comp]
    change IsIso (ev.map ((ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} s).unit.app _ ≫
      c))
    rw [show (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} s).unit.app _ ≫ c =
        Φ.map ((ProEtale.upperStarLowerStarAdjunction _ s).unit.app N) from
      unit_app_comp_lowerStar_map_sheafComposeForget₂CompUpperStarIso_hom_app R s N]
    change IsIso (U.map (((ProEtale.upperStarLowerStarAdjunction _ s).unit.app N).hom.app _))
    have := isIso_terminalSectionsModule_unit s hs N
    infer_instance
  change IsIso (ev.map (adj.unit.app P))
  refine (isIso_comp_left_iff (ev.map e.hom) _).1 ?_
  have he : e.hom ≫ adj.unit.app P = adj.unit.app (Φ.obj N) ≫
      ((ProEtale.upperStar Ab.{u + 1} s) ⋙ (ProEtale.lowerStar Ab.{u + 1} s)).map e.hom :=
    adj.unit.naturality e.hom
  rw [← ev.map_comp, he, ev.map_comp]
  infer_instance

end AbelianSections

section CoefficientSections

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private theorem isIso_moduleCatHom_of_bijective {R : Type*} [Ring R] {V W : ModuleCat R}
    (f : V ⟶ W) (hf : Function.Bijective f) : IsIso f :=
  (ConcreteCategory.isIso_iff_bijective f).2 hf

private theorem isIso_coefficientSections_map_of_isIso_terminalSections {X : Scheme.{u}}
    {M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)} (f : M ⟶ N)
    (h : IsIso (f.hom.hom.app (op (Scheme.ProEt.mk (𝟙 X))))) :
    IsIso ((condensedRingCoefficientSections Λ X).map f) := by
  let T := Scheme.ProEt.mk (𝟙 X)
  let G := condensedRingCoefficientSections Λ X
  let _ : ((Scheme.ProEt.topology X).W (A := Ab.{u + 1})).IsMonoidal :=
    GrothendieckTopology.W.monoidal
  let φ (P : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :=
    (Mod.regularHomAddEquiv P).trans (Sheaf.unitHomEvalAddEquiv (Scheme.ProEt.isTerminalMkId X) P.X)
  let g : (Mod.regular (condensedRingObj Λ X) ⟶ M) →
      (Mod.regular (condensedRingObj Λ X) ⟶ N) := fun x ↦ x ≫ f
  have hg : φ N ∘ g = (f.hom.hom.app (op T)) ∘ φ M := by
    funext x
    rfl
  have hb : Function.Bijective (f.hom.hom.app (op T)) := (ConcreteCategory.isIso_iff_bijective _).1 h
  have hcomp : Function.Bijective (φ N ∘ g) := hg.symm ▸ hb.comp (φ M).bijective
  exact isIso_moduleCatHom_of_bijective (G.map f) (((φ N).bijective.of_comp_iff' g).1 hcomp)

end CoefficientSections

/-- For a closed geometric point of the spectrum of a strictly henselian local ring, the unit
of pullback and direct image is invertible on sections with condensed coefficients. -/
abbrev StrictlyHenselianCoefficientSectionsUnitStatement : Prop :=
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
    {F : Type u} [Field F] [IsAlgClosed F] (s : Spec (.of F) ⟶ Spec (.of A)),
    s (IsLocalRing.closedPoint F) = IsLocalRing.closedPoint A →
    ∀ M : Mod (Sheaf (Scheme.ProEt.topology (Spec (.of A))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of A))),
      IsIso ((condensedRingCoefficientSections Λ (Spec (.of A))).map
        ((CondensedRing.upperStarLowerStarAdjunction Λ s).unit.app M))

theorem isIso_coefficientSections_unit : StrictlyHenselianCoefficientSectionsUnitStatement.{u} := by
  intro Λ hΛ hComm A hA hHensel F hF hAlg s hs M
  apply isIso_coefficientSections_map_of_isIso_terminalSections
  let ev := (sheafSections (Scheme.ProEt.topology (Spec (.of A))) Ab.{u + 1}).obj
    (op (Scheme.ProEt.mk (𝟙 (Spec (.of A)))))
  let unit := (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} s).unit.app M.X
  let c := (ProEtale.lowerStar Ab.{u + 1} s).map (upperStarUnitHom Λ s M)
  have hUnit : IsIso (ev.map unit) := isIso_terminalSectionsAbelian_unit s hs M.X
  have hc : IsIso (ev.map c) := inferInstance
  have hcomp : IsIso (ev.map (unit ≫ c)) := by
    rw [ev.map_comp]
    exact IsIso.comp_isIso' hUnit hc
  change IsIso (ev.map ((CondensedRing.upperStarLowerStarAdjunction Λ s).unit.app M).hom)
  rw [show ((CondensedRing.upperStarLowerStarAdjunction Λ s).unit.app M).hom = unit ≫ c from
    CondensedRing.upperStarLowerStarAdjunction_unit_app_hom Λ s M]
  exact hcomp

end Langlands.Henniart.Laumon
