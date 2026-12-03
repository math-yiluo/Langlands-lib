import Langlands.Cohomology.ArtinComparison.ComplexPointsConservative
import Langlands.Cohomology.ArtinComparison.DirectImage
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! # Stalks of higher classical direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

/-- The direct image of the chosen classical injective resolution, term by term. -/
def directImageResolution (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) :
    CochainComplex (ModuleSheaf X.left R) ℕ :=
  ((directImage X R).mapHomologicalComplex _).obj (injectiveResolution F).cocomplex

set_option hygiene false in
local notation "ιₛ" => sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{0} R)

/-- Forget the sheaf condition in each degree of the direct-imaged resolution. -/
def directImagePresheafResolution
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) :
    CochainComplex (X.left.Etaleᵒᵖ ⥤ ModuleCat.{0} R) ℕ :=
  ((ιₛ).mapHomologicalComplex _).obj (directImageResolution X R F)

/-- Presheaf homology before enforcing the sheaf condition. -/
def higherDirectImagePresheaf (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R)
    (q : ℕ) : X.left.Etaleᵒᵖ ⥤ ModuleCat.{0} R :=
  (directImagePresheafResolution X R F).homology q

/-- The two homology objects, computed in sheaves and presheaves, have the same étale stalk. -/
def higherDirectImageStalkIso (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R)
    (q : ℕ) (x : complexPoints X) :
    (complexEtalePoint X x).sheafFiber.obj ((higherDirectImage X R q).obj F) ≅
      (complexEtalePoint X x).presheafFiber.obj (higherDirectImagePresheaf X R F q) := by
  let p := complexEtalePoint X x
  let K := directImageResolution X R F
  let L := directImagePresheafResolution X R F
  let e := (Functor.mapHomologicalComplexCompIso
    (p.sheafToPresheafCompPresheafFiberIso (A := ModuleCat.{0} R)) (ComplexShape.up ℕ)).app K
  exact p.sheafFiber.mapIso ((injectiveResolution F).isoRightDerivedObj (directImage X R) q) ≪≫
    ((K.sc q).mapHomologyIso p.sheafFiber).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) _ q).mapIso e.symm ≪≫
    (L.sc q).mapHomologyIso p.presheafFiber

/-- Every section of the presheaf dies on an étale refinement at the specified complex point. -/
def EffacedAtComplexPoints (P : X.left.Etaleᵒᵖ ⥤ ModuleCat.{0} R) : Prop :=
  ∀ (x : complexPoints X) (U : X.left.Etale) (z : (complexEtalePoint X x).fiber.obj U)
    (a : P.obj (op U)),
    ∃ (V : X.left.Etale) (f : V ⟶ U) (v : (complexEtalePoint X x).fiber.obj V),
      (complexEtalePoint X x).fiber.map f v = z ∧ P.map f.op a = 0

omit [LocallyOfFiniteType X.hom] in
private theorem isZero_presheafFiber_of_effaced {P : X.left.Etaleᵒᵖ ⥤ ModuleCat.{0} R}
    (h : EffacedAtComplexPoints X R P) (x : complexPoints X) :
    IsZero ((complexEtalePoint X x).presheafFiber.obj P) := by
  let p := complexEtalePoint X x
  rw [ModuleCat.isZero_iff_subsingleton]
  suffices hall : ∀ a : (p.presheafFiber (A := ModuleCat.{0} R)).obj P, a = 0 from
    ⟨fun a b => (hall a).trans (hall b).symm⟩
  intro a
  obtain ⟨U, z, s, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := P) a
  obtain ⟨V, f, v, hf, hs⟩ := h x U z s
  have hw := (p.toPresheafFiber_eq_iff' (P := P) U z s 0).2 ⟨V, f, v, hf, by simpa using hs⟩
  simpa using hw

/-- Étale-local effacement implies the vanishing of the associated higher direct image. -/
theorem isZero_higherDirectImage_of_effaced
    (F : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (q : ℕ)
    (h : EffacedAtComplexPoints X R (higherDirectImagePresheaf X R F q)) :
    IsZero ((higherDirectImage X R q).obj F) :=
  isZero_of_complexEtaleStalks X R _ (fun x =>
    (isZero_presheafFiber_of_effaced X R h x).of_iso (higherDirectImageStalkIso X R F q x))

end Langlands.Cohomology.ArtinComparison
