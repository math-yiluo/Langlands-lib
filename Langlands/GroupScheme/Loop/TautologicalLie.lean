import Langlands.GroupScheme.Loop.LieChart
import Langlands.GroupScheme.OrbitGerbe
import Langlands.GroupScheme.Lie.RelativeVectorAffineProof
import Langlands.GroupScheme.Lie.ElementCentralizerTangent

/-! # The tautological vector belongs to the Lie algebra of its stabilizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.LieChart

open Langlands.GroupScheme.Lie FppfTorsor.TwistBaseChange

section
variable {S T : Scheme.{u}} {G J : GroupScheme S} {V : Over S} [ModObj G.X V]
  (C : LieChart G V)

/-- The infinitesimal element attached to a vector fixes the vector itself. -/
def SelfCentralizing (C : LieChart G V) : Prop :=
  ∀ {W : Over S} (x : W ⟶ V),
    (C.points W x).val • (infinitesimalProj W ≫ x) = infinitesimalProj W ≫ x

theorem selfCentralizing_of_id
    (h : (C.points V (𝟙 V)).val • infinitesimalProj V = infinitesimalProj V) :
    C.SelfCentralizing := by
  intro W x
  have e := congrArg (fun f => infinitesimalMap x ≫ f) h
  rw [ModObj.comp_smul, infinitesimalMap_proj, ← C.naturality, Category.comp_id] at e
  exact e

attribute [local instance] pulled

theorem SelfCentralizing.pullback {C : LieChart G V} (h : C.SelfCentralizing)
    (b : T ⟶ S) : (C.pullback b).SelfCentralizing := by
  intro W x
  apply (point b V (infinitesimal W)).injective
  apply (cancel_epi (infinitesimalOverIso b W).inv).mp
  rw [point_smul, ModObj.comp_smul]
  have he : (infinitesimalOverIso b W).inv ≫ point b V (infinitesimal W)
      (infinitesimalProj W ≫ x) =
      infinitesimalProj ((Over.map b).obj W) ≫ point b V W x := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ ((infinitesimalProj W).left ≫ x.left) ≫ _ = _
    rw [Category.id_comp, Category.assoc]
    rfl
  rw [he]
  change project b G W ((C.pullback b).points W x).val • _ = _
  rw [project_points, h]

/-- Lift to the stabilizer and check the identity-kernel condition by monicity. -/
theorem SelfCentralizing.lift {C : LieChart G V} (h : C.SelfCentralizing)
    {θ : J ⟶ G} {y : 𝟙_ _ ⟶ V} (ht : FppfTorsor.IsOrbitStabilizer θ y) :
    ∃ j : relativeKernel J (𝟙_ _), j.val ≫ θ.hom.hom = (C.points _ y).val := by
  have hs := h y
  rw [Subsingleton.elim (infinitesimalProj (𝟙_ (Over S))) (toUnit _)] at hs
  obtain ⟨j, hj⟩ := (ht.2 _).mp hs
  have := ht.1
  refine ⟨⟨j, ?_⟩, hj⟩
  apply (cancel_mono θ.hom.hom).mp
  rw [Category.assoc, hj, (C.points _ y).property, MonObj.one_comp]

end

section
variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]
  [a : ModObj G.X (vectorScheme G)] (V : RelativeVector G) (e : vectorScheme G ≅ V.X)
  (ha : ∀ (T : Over (Spec R)) (g : T ⟶ G.X) (x : T ⟶ vectorScheme G),
    (g • x) ≫ e.hom = V.adjointAction.act g (x ≫ e.hom))

/-- Transport relative Lie coordinates along an equivariant comparison. -/
def ofVector : LieChart G (vectorScheme G) where
  points W := (Iso.homCongr (Iso.refl W) e).trans (V.points W)
  naturality f x := by
    change (V.points _ (𝟙 _ ≫ (f ≫ x) ≫ e.hom)).val =
      _ ≫ (V.points _ (𝟙 _ ≫ x ≫ e.hom)).val
    rw [Category.id_comp, Category.id_comp, Category.assoc, V.naturality]
  adjoint g x := by
    change (V.points _ (𝟙 _ ≫ (g • x) ≫ e.hom)).val =
      _ * (V.points _ (𝟙 _ ≫ x ≫ e.hom)).val * _
    rw [Category.id_comp, Category.id_comp, ha, V.adjoint_spec]

end

open GeneralLinear.DualNumber

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [CommRing A] [Algebra k A]

/-- The dual-number point of a Lie element fixes the constant lift of the
element over any coefficient algebra. -/
theorem conjugation_self (X : lieKernel G A) :
    lieKernelConjugation G X.val (lieKernelMap G (TrivSqZeroExt.inlAlgHom k A A) X) =
      lieKernelMap G (TrivSqZeroExt.inlAlgHom k A A) X := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k G inferInstance inferInstance
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have hm : Mono ρ.hom.hom := Over.mono_of_mono_left _
  apply lieKernelTarget_injective ρ (DualNumber A) hm
  rw [targetMap_conjugation]
  have hx : X.val ≫ ρ.hom.hom = pointUnit (ρ.tangentMatrix A X) :=
    (congrArg Subtype.val (ρ.pointKernelEquiv_tangentMatrix A X)).symm
  rw [hx, ← ρ.pointKernelEquiv_tangentMatrix, ρ.tangentMatrix_naturality]
  exact generalLinear_self_conjugation _

variable [a : ModObj G.X (vectorScheme G)]

private theorem self_affine (C : LieChart G (vectorScheme G)) (ha : RepresentsAdjoint G a)
    (hc : ∀ x : Additive (lieKernel G A), affineThickeningMap A ≫
      (C.points _ (vectorPoints G A x)).val.left = x.toMul.val.left)
    (x : Additive (lieKernel G A)) :
    (C.points _ (vectorPoints G A x)).val • (infinitesimalProj _ ≫ vectorPoints G A x) =
      infinitesimalProj _ ≫ vectorPoints G A x := by
  let R := CommRingCat.of k
  let W := (algSpec R).obj (op (CommAlgCat.of R A))
  let U := (algSpec R).obj (op (CommAlgCat.of R (DualNumber A)))
  let f : U ⟶ infinitesimal W := Over.homMk (affineThickeningMap A) (by
    change affineThickeningMap A ≫ Limits.prod.fst ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber A)))
    rw [← Category.assoc, affineThickeningMap, Limits.prod.lift_fst, ← Spec.map_comp]
    rfl)
  have : IsIso ((Over.forget _).map f) := affineThickeningMap_isIso A
  have : IsIso f := isIso_of_reflects_iso f (Over.forget _)
  have h1 : f ≫ (C.points _ (vectorPoints G A x)).val = x.toMul.val :=
    Over.OverMorphism.ext (hc x)
  have h2 : f ≫ infinitesimalProj W =
      (algSpec R).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k A A)).op := by
    apply Over.OverMorphism.ext
    change affineThickeningMap A ≫ Limits.prod.fst = _
    rw [affineThickeningMap, Limits.prod.lift_fst]
    rfl
  apply (cancel_epi f).mp
  rw [ModObj.comp_smul, h1, ← Category.assoc, h2, ← vectorPoints_naturality]
  exact (ha _ _ _).trans (congrArg (vectorPoints G (DualNumber A))
    (congrArg Additive.ofMul (conjugation_self x.toMul)))

theorem exists_selfCentralizing (ha : RepresentsAdjoint G a) :
    ∃ C : LieChart G (vectorScheme G), C.SelfCentralizing := by
  obtain ⟨⟨V⟩, hv⟩ := relativeVectorAffine.2 G
  obtain ⟨e, he, _, heq⟩ := hv V
  let C := ofVector V e (heq a ha)
  refine ⟨C, C.selfCentralizing_of_id ?_⟩
  obtain ⟨x, hx⟩ := (vectorPoints G (functionAlgebra G)).surjective (𝟙 (vectorScheme G))
  have h := self_affine C ha (A := functionAlgebra G) (by
    intro y
    change _ ≫ (V.points _ (𝟙 _ ≫ vectorPoints G _ y ≫ e.hom)).val.left = _
    rw [Category.id_comp]
    exact he _ y) x
  rw [hx] at h
  change (C.points _ (𝟙 _)).val • (infinitesimalProj _ ≫ 𝟙 (vectorScheme G)) =
    infinitesimalProj _ ≫ 𝟙 (vectorScheme G) at h
  rw [Category.comp_id] at h
  exact h

end Langlands.GroupScheme.Loop.LieChart
