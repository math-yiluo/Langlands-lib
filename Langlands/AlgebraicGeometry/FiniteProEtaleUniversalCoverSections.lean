import Langlands.AlgebraicGeometry.FiniteEtaleMonodromyScalarExtension
import Langlands.AlgebraicGeometry.ProEtaleGeometricGermComparison
import WeilConjectures.SixFunctors.ProEtale.Comparison.UniversalCoverConstant
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyCoverDescent

/-!
# Evaluation on the universal pro-étale cover

A section of the pro-étale comparison pullback over the universal cover gives a
stalk element at the lifted geometric point. Inverse transport of the lift
realizes the finite étale monodromy on these sections.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.FiniteEtale
open AlgebraicGeometry.ProEtale

namespace Langlands.AlgebraicGeometry

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (t : Spec (.of Ω) ⟶ X) {Λ : Type (u + 1)} [CommRing Λ]
  (B : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))

/-- The pro-étale germ at a lift of `t`, expressed in the étale stalk. -/
def proEtaleCoverStalkEval {P : X.ProEt} (z : Spec (.of Ω) ⟶ P.left) (hz : z ≫ P.hom = t) :
    ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj.obj (op P) ⟶
      (pointSmallEtale t).sheafFiber.obj B :=
  (geometricProEtalePoint t).toPresheafFiber P (ULift.up (Over.homMk z hz))
      ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj ≫
    (etaleToProEtaleGeometricStalkIso t Λ).inv.app B

/-- Evaluation commutes with restriction of a section to a smaller object. -/
theorem proEtaleCoverStalkEval_restrict {P Q : X.ProEt} (a : Q ⟶ P)
    (z : Spec (.of Ω) ⟶ Q.left) (hz : z ≫ Q.hom = t) :
    ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj.map a.op ≫
        proEtaleCoverStalkEval t B z hz =
      proEtaleCoverStalkEval t B (z ≫ a.left) ((Category.assoc _ _ _).trans
        ((congrArg (z ≫ ·) (MorphismProperty.Over.w a)).trans hz)) := by
  have h : (geometricProEtalePoint t).fiber.map a (ULift.up (Over.homMk z hz)) =
      ULift.up (Over.homMk (z ≫ a.left) ((Category.assoc _ _ _).trans
        ((congrArg (z ≫ ·) (MorphismProperty.Over.w a)).trans hz))) := by
    apply ULift.ext
    apply Over.OverMorphism.ext
    rfl
  rw [proEtaleCoverStalkEval, proEtaleCoverStalkEval]
  exact
    (GrothendieckTopology.Point.toPresheafFiber_w_assoc (geometricProEtalePoint t) a _ _ _).trans
    (congrArg (fun y ↦ (geometricProEtalePoint t).toPresheafFiber P y
      ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj ≫
        (etaleToProEtaleGeometricStalkIso t Λ).inv.app B) h)

/-- The morphism of the pro-étale site from `P` to the image of an étale object `Q`, given by a
morphism `a : P.left ⟶ Q.left` over `X`. -/
def proEtaleHomToEtale {P : X.ProEt} {Q : X.Etale} (a : P.left ⟶ Q.left)
    (ha : a ≫ Q.hom = P.hom) : P ⟶ (Scheme.toProEt X).obj Q :=
  MorphismProperty.Over.homMk a ha

/-- Pull a section on an étale object back to an object of the pro-étale site. -/
def proEtalePullEtaleSection {P : X.ProEt} {Q : X.Etale}
    (a : P.left ⟶ Q.left) (ha : a ≫ Q.hom = P.hom) :
    B.obj.obj (op Q) ⟶ ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj.obj (op P) :=
  ((comparisonAdjunction (ModuleCat.{u + 1} Λ) X).unit.app B).hom.app (op Q) ≫
    ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj.map (proEtaleHomToEtale a ha).op

set_option maxHeartbeats 1300000 in
/-- The germ of the pro-étale pullback of a section is its étale germ at the image lift. -/
theorem proEtaleCoverStalkEval_pullEtaleSection {P : X.ProEt} {Q : X.Etale}
    (a : P.left ⟶ Q.left) (ha : a ≫ Q.hom = P.hom) (z : Spec (.of Ω) ⟶ P.left)
    (hz : z ≫ P.hom = t) :
    proEtalePullEtaleSection B a ha ≫ proEtaleCoverStalkEval t B z hz =
      (pointSmallEtale t).toPresheafFiber Q
        (Over.homMk (z ≫ a) ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) ha).trans hz)))
        B.obj := by
  let f : P ⟶ (Scheme.toProEt X).obj Q := proEtaleHomToEtale a ha
  let w : (pointSmallEtale t).fiber.obj Q :=
    Over.homMk (z ≫ a) ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) ha).trans hz))
  have hw : (geometricProEtalePoint t).fiber.map f (ULift.up (Over.homMk z hz)) = ULift.up w := by
    apply ULift.ext
    apply Over.OverMorphism.ext
    rfl
  have h₁ : ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj.map f.op ≫
      (geometricProEtalePoint t).toPresheafFiber P (ULift.up (Over.homMk z hz))
        ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj =
      (geometricProEtalePoint t).toPresheafFiber ((Scheme.toProEt X).obj Q) (ULift.up w)
        ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj :=
    (GrothendieckTopology.Point.toPresheafFiber_w (geometricProEtalePoint t) f _ _).trans
      (congrArg (fun y ↦ (geometricProEtalePoint t).toPresheafFiber ((Scheme.toProEt X).obj Q) y
        ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B).obj) hw)
  have hg := etaleToProEtaleGeometricStalkIso_germ t Λ B Q w
  simp only [proEtalePullEtaleSection, proEtaleCoverStalkEval]
  refine Eq.trans ?_ (((etaleToProEtaleGeometricStalkIso t Λ).app B).eq_comp_inv.2 hg).symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun m ↦ _ ≫ m) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁))

section UniversalCover

variable {Ω₀ : Type u} [Field Ω₀] (U : UniversalCovers X Ω₀)
  (t₀ : Spec (.of (AlgebraicClosure Ω₀)) ⟶ X) [Finite Λ]
  {B₀ : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (hB : IsFiniteLocallyConstantSheaf B₀)

local instance : WeaklyEtale (U.proj t₀) := U.weaklyEtale_proj t₀

include hB in
/-- Every stalk element of the étale sheaf is the evaluation of a pro-étale
section over the universal cover. -/
theorem surjective_proEtaleCoverStalkEval :
    Function.Surjective
      (proEtaleCoverStalkEval t₀ B₀ (P := ProEt.mk (U.proj t₀)) (U.pt t₀) (U.pt_proj t₀)) := by
  intro v
  obtain ⟨Q, w, s, hw⟩ := exists_germ_finiteEtale t₀ hB v
  obtain ⟨a, ha⟩ := (U.bijective_fiber t₀ Q).surjective w
  refine ⟨proEtalePullEtaleSection B₀ (P := ProEt.mk (U.proj t₀)) (Q := Q.obj) a.1 a.2 s, ?_⟩
  have eq := ConcreteCategory.congr_hom
    (proEtaleCoverStalkEval_pullEtaleSection t₀ B₀ (P := ProEt.mk (U.proj t₀)) (Q := Q.obj) a.1 a.2
      (U.pt t₀) (U.pt_proj t₀)) s
  exact eq.trans ((congrArg (fun z : (fiber t₀).obj Q ↦
    (pointSmallEtale t₀).toPresheafFiber Q.obj z B₀.obj s) ha).trans hw)

include hB in
set_option maxHeartbeats 1700000 in
/-- The evaluation is bijective. The comparison unit and localization identify
the two spaces of sections over the universal cover, so their cardinality is
that of the étale stalk. -/
theorem bijective_proEtaleCoverStalkEval :
    Function.Bijective
      (proEtaleCoverStalkEval t₀ B₀ (P := ProEt.mk (U.proj t₀)) (U.pt t₀) (U.pt_proj t₀)) := by
  let H := (Etale.upperStar (ModuleCat.{u + 1} Λ) (U.proj t₀)).obj B₀
  let Γp := Sheaf.Γ (ProEt.topology (U.cover t₀)) (ModuleCat.{u + 1} Λ)
  let sE := (sheafSections (U.cover t₀).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj
    (op (Etale.mk (𝟙 (U.cover t₀))))
  let sP := (sheafSections (ProEt.topology (U.cover t₀)) (ModuleCat.{u + 1} Λ)).obj
    (op (ProEt.mk (𝟙 (U.cover t₀))))
  have := isIso_comparisonAdjunction_unit (ModuleCat.{u + 1} Λ) (U.cover t₀)
  let e : sE.obj H ≅ sP.obj ((comparisonUpperStar (ModuleCat.{u + 1} Λ) (U.cover t₀)).obj H) :=
    sE.mapIso (asIso ((comparisonAdjunction (ModuleCat.{u + 1} Λ) (U.cover t₀)).unit.app H))
  have : IsIso (germ (ModuleCat.{u + 1} Λ) (U.proj t₀)
      ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B₀) (diagLift (ProEt.mk (U.proj t₀)))) :=
    isIso_germ_diagLift (A := ModuleCat.{u + 1} Λ) _ (ProEt.mk (U.proj t₀))
  let c : ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B₀).obj.obj
      (op (ProEt.mk (U.proj t₀))) ≅ sE.obj H :=
    asIso (germ (ModuleCat.{u + 1} Λ) (U.proj t₀)
        ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B₀) (diagLift (ProEt.mk (U.proj t₀)))) ≪≫
      Γp.mapIso ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) (U.proj t₀)).app B₀) ≪≫
      (Sheaf.ΓNatIsoSheafSections _ (ModuleCat.{u + 1} Λ)
        (ProEt.isTerminalMkId (U.cover t₀))).app _ ≪≫ e.symm
  let d : ToType (sE.obj H) ≃ ToType ((pointSmallEtale t₀).sheafFiber.obj B₀) :=
    (Equiv.ofBijective _ (U.bijective_sectionsGerm_upperStar t₀ hB)).trans
      (((Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} Λ) (U.proj t₀)
          (U.pt t₀)).app B₀).toLinearEquiv.toEquiv.trans
      (Equiv.cast (congrArg (fun s : Spec (.of (AlgebraicClosure Ω₀)) ⟶ X ↦
        ToType (((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj B₀))
          (U.pt_proj t₀))))
  have : Module.Finite Λ (((pointSmallEtale t₀).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj B₀) :=
    (ModuleCat.isFinitelyGenerated_iff _).1 (hB.toIsFiniteSheaf.isFinitelyGenerated_sheafFiber _ t₀)
  have : Finite (ToType (((pointSmallEtale t₀).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj B₀)) :=
    Module.finite_of_finite Λ
  let f := c.toLinearEquiv.toEquiv.trans d
  have : Finite (ToType (((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B₀).obj.obj
      (op (ProEt.mk (U.proj t₀))))) :=
    Finite.of_injective f f.injective
  exact (surjective_proEtaleCoverStalkEval U t₀ hB).bijective_of_nat_card_le
    (Nat.card_congr f).le

variable (π : Type u) [Group π] [∀ Q, MulAction π ((fiber t₀).obj Q)]
  [PreGaloisCategory.IsNaturalSMul (fiber t₀) π]

set_option maxHeartbeats 2300000 in
/-- Evaluating a pro-étale section at the inverse transport of the chosen lift
acts by the corresponding element of the fundamental group in the étale stalk. -/
theorem proEtaleUniversalCover_eval_inverseTransport (g : π)
    (v : ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).obj B₀).obj.obj
      (op (ProEt.mk (U.proj t₀)))) :
    let γ := PreGaloisCategory.toAut (fiber t₀) π g
    proEtaleCoverStalkEval t₀ B₀ (P := ProEt.mk (U.proj t₀)) (U.pt t₀ ≫ (U.transport γ.asIso).inv)
        ((Category.assoc _ _ _).trans ((congrArg (U.pt t₀ ≫ ·)
          (U.transport_inv_proj γ.asIso)).trans (U.pt_proj t₀))) v =
      hB.galoisRep t₀ π g
        (proEtaleCoverStalkEval t₀ B₀ (P := ProEt.mk (U.proj t₀)) (U.pt t₀) (U.pt_proj t₀) v) := by
  let γ := PreGaloisCategory.toAut (fiber t₀) π g
  let x := U.pt t₀
  let y := x ≫ (U.transport γ.asIso).inv
  have hx : x ≫ (U.proj t₀) = t₀ := U.pt_proj t₀
  have hy : y ≫ (U.proj t₀) = t₀ :=
    (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (U.transport_inv_proj γ.asIso)).trans hx)
  let ev₀ := proEtaleCoverStalkEval t₀ B₀ (P := ProEt.mk (U.proj t₀)) x hx
  let ev₁ := proEtaleCoverStalkEval t₀ B₀ (P := ProEt.mk (U.proj t₀)) y hy
  change ev₁ v = hB.galoisRep t₀ π g (ev₀ v)
  obtain ⟨Q, w, s, hw⟩ := exists_germ_finiteEtale t₀ hB (ev₀ v)
  obtain ⟨a, ha⟩ := (U.bijective_fiber t₀ Q).surjective w
  let s' := proEtalePullEtaleSection B₀ (P := ProEt.mk (U.proj t₀)) (Q := Q.obj) a.1 a.2 s
  have ha₀ : fiberMk t₀ Q (x ≫ a.1)
      ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) a.2).trans hx)) = w := ha
  have hv : s' = v := (bijective_proEtaleCoverStalkEval U t₀ hB).1 <| by
    have hs := ConcreteCategory.congr_hom
      (proEtaleCoverStalkEval_pullEtaleSection t₀ B₀ (P := ProEt.mk (U.proj t₀)) (Q := Q.obj)
        a.1 a.2 x hx) s
    exact hs.trans ((congrArg (fun z : (fiber t₀).obj Q ↦
      (pointSmallEtale t₀).toPresheafFiber Q.obj z B₀.obj s) ha₀).trans hw)
  have ha₁ : fiberMk t₀ Q (y ≫ a.1)
      ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) a.2).trans hy)) = g • w := by
    have h := U.transport_fiber γ.asIso.symm Q a.1 a.2
    have he : (U.transport γ.asIso.symm).hom = (U.transport γ.asIso).inv := by
      have hh := U.transport_trans γ.asIso γ.asIso.symm
      rw [Iso.self_symm_id, U.transport_refl] at hh
      exact (Iso.hom_comp_eq_id (U.transport γ.asIso)).1 (congrArg Iso.hom hh).symm
    apply fiber_ext t₀
    have hh := congrArg (fun z : (fiber t₀).obj Q ↦ z.left) h
    change x ≫ (U.transport γ.asIso.symm).hom ≫ a.1 = (γ.asIso.hom.app Q _).left at hh
    exact (Category.assoc x _ a.1).trans ((congrArg (fun m ↦ x ≫ m ≫ a.1) he.symm).trans
      (hh.trans ((congrArg (fun z : (fiber t₀).obj Q ↦ (γ.asIso.hom.app Q z).left) ha₀).trans
        (congrArg (fun z : (fiber t₀).obj Q ↦ z.left)
          (PreGaloisCategory.toAut_hom_app_apply (F := fiber t₀) (G := π) g w)))))
  have hs := ConcreteCategory.congr_hom
    (proEtaleCoverStalkEval_pullEtaleSection t₀ B₀ (P := ProEt.mk (U.proj t₀)) (Q := Q.obj)
      a.1 a.2 y hy) s
  rw [← hw, galoisRep_germ_finiteEtale t₀ hB π g Q w s]
  exact (congrArg ev₁ hv).symm.trans (hs.trans (congrArg
    (fun z : (fiber t₀).obj Q ↦ (pointSmallEtale t₀).toPresheafFiber Q.obj z B₀.obj s) ha₁))

end UniversalCover

end Langlands.AlgebraicGeometry
