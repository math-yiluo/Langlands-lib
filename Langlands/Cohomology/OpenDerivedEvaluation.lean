import Langlands.Cohomology.DerivedComparison
import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Sheaf.Equivariant.AnalyticOpenEtaleDerived
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Topology.Sheaves.Functors

/-! # Derived evaluation on an open subset -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.OpenDerivedEvaluation

variable {X : TopCat.{u}} (U : Opens X) (R : Type u) [CommRing R]

local notation "Yᵤ" => TopCat.of U
local notation "k" => U.isOpenEmbedding.functor
local notation "JX" => Opens.grothendieckTopology X
local notation "JY" => Opens.grothendieckTopology Yᵤ

local instance : (k).IsContinuous JY JX := U.isOpenEmbedding.functor_isContinuous

/-- The restriction of a sheaf of modules to an open subspace. -/
abbrev restrict : X.Sheaf (ModuleCat.{u} R) ⥤ (Yᵤ).Sheaf (ModuleCat.{u} R) :=
  U.isOpenEmbedding.sheafPullback (ModuleCat.{u} R)

/-- Evaluation of a sheaf on the specified open of the ambient space. -/
abbrev evaluation : X.Sheaf (ModuleCat.{u} R) ⥤ (ModuleCat.{u} R) :=
  sheafToPresheaf JX (ModuleCat.{u} R) ⋙
    (CategoryTheory.evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op U)

private def inclusionLabels (V : Opens X) : Type u := ULift.{u} (PLift (V ≤ U))

private instance (V : Opens X) : Subsingleton (inclusionLabels U V) :=
  inferInstanceAs (Subsingleton (ULift.{u} (PLift (V ≤ U))))

private def openInclusionFactor (V : Opens X) (h : V ≤ U) :
    V ⟶ (k).obj ((Opens.map U.inclusion').obj V) :=
  eqToHom ((Opens.functor_map_eq_inf U V).trans (inf_eq_left.mpr h)).symm

private def finalOpens (V : Opens X) :
    Discrete (inclusionLabels U V) ⥤ CostructuredArrow (k).op (op V) :=
  Discrete.functor fun h => CostructuredArrow.mk (openInclusionFactor U V h.down.down).op

private def comparisonToLabel (V : Opens X) (s : CostructuredArrow (k).op (op V)) :
    StructuredArrow s (finalOpens U V) := by
  have hVU : V ≤ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := s.hom.unop.le hx
    exact y.2
  have h : (Opens.map U.inclusion').obj V ≤ s.left.unop := by
    have hl := ((Opens.map U.inclusion').map s.hom.unop).le
    simpa only [Functor.op_obj, unop_op, Opens.map_functor_eq] using hl
  refine StructuredArrow.mk (Y := Discrete.mk (ULift.up (PLift.up hVU)))
    (CostructuredArrow.homMk (homOfLE h).op ?_)
  exact Subsingleton.elim _ _

private instance finalOpens_final (V : Opens X) : (finalOpens U V).Final where
  out s := by
    let b := comparisonToLabel U V s
    have : Nonempty (StructuredArrow s (finalOpens U V)) := ⟨b⟩
    apply zigzag_isConnected
    intro a b
    apply Zigzag.of_hom
    have h : a.right = b.right := Discrete.ext (Subsingleton.elim _ _)
    refine StructuredArrow.homMk (eqToHom h) ?_
    apply CostructuredArrow.hom_ext
    exact Subsingleton.elim _ _

private instance (V : (Opens X)ᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow (k).op V) (ModuleCat.{u} R) := by
  obtain ⟨V⟩ := V
  have : Subsingleton (inclusionLabels U V) := inferInstanceAs
    (Subsingleton (ULift.{u} (PLift (V ≤ U))))
  exact hasExactColimitsOfShape_of_final (ModuleCat.{u} R) (finalOpens U V)

private instance : PreservesFiniteLimits
    ((k).op.lan : ((Opens Yᵤ)ᵒᵖ ⥤ (ModuleCat.{u} R)) ⥤ (Opens X)ᵒᵖ ⥤ (ModuleCat.{u} R)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u}
  intro K _ _
  apply preservesLimitsOfShape_of_evaluation _ K
  intro V
  exact preservesLimitsOfShape_of_natIso
    (Langlands.Sheaf.SiteDirectImage.lanEvaluationIso k R V).symm

/-- Extension by zero along the open inclusion: the sheafification of the left Kan
extension along the open-inclusion functor of open sets. -/
def extensionByZero : (Yᵤ).Sheaf (ModuleCat.{u} R) ⥤ X.Sheaf (ModuleCat.{u} R) :=
  Langlands.Sheaf.SiteDirectImage.inverseImage k R JY JX

/-- Extension by zero is left adjoint to restriction. -/
def extensionByZeroAdjunction : extensionByZero U R ⊣ restrict U R :=
  Langlands.Sheaf.SiteDirectImage.adjunction k R JY JX

instance : PreservesFiniteLimits (extensionByZero U R) := by
  dsimp only [extensionByZero, Langlands.Sheaf.SiteDirectImage.inverseImage,
    Functor.sheafPullbackConstruction.sheafPullback]
  have h₁ : PreservesFiniteLimits (sheafToPresheaf JY (ModuleCat.{u} R)) := inferInstance
  have h₂ : PreservesFiniteLimits
      ((k).op.lan : ((Opens Yᵤ)ᵒᵖ ⥤ (ModuleCat.{u} R)) ⥤ (Opens X)ᵒᵖ ⥤ (ModuleCat.{u} R)) :=
    inferInstance
  have h₃ : PreservesFiniteLimits (presheafToSheaf JX (ModuleCat.{u} R)) := inferInstance
  exact comp_preservesFiniteLimits _ _

instance : (restrict U R).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (extensionByZeroAdjunction U R)

instance : PreservesFiniteLimits (restrict U R) := by
  have : (restrict U R).IsRightAdjoint := (extensionByZeroAdjunction U R).isRightAdjoint
  infer_instance

instance : PreservesFiniteColimits (restrict U R) := by
  let _ : (TopCat.Sheaf.pullback (ModuleCat.{u} R) U.inclusion').IsLeftAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) U.inclusion').isLeftAdjoint
  exact preservesFiniteColimits_of_natIso (U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} R))

instance : (restrict U R).Additive where
  map_add := rfl

instance : (evaluation U R).Additive where
  map_add := rfl

private theorem image_top : (k).obj ⊤ = U := by
  rw [← Opens.inclusion'_map_eq_top U, Opens.functor_map_eq_inf, inf_idem]

/-- Sections on an open equal global sections of the restricted sheaf. -/
def evaluationIso : evaluation U R ≅ restrict U R ⋙ Langlands.Sheaf.CompactSupport.globalSections
    (X := Yᵤ) (R := R) :=
  NatIso.ofComponents (fun F => F.obj.mapIso (eqToIso (congrArg op (image_top U).symm)))
    (fun f => (f.hom.naturality _).symm)

/-- Higher right derived evaluation computes the ordinary cohomology on the open. -/
def rightDerivedEvaluationIso (n : ℕ) :
    (evaluation U R).rightDerived n ≅
      restrict U R ⋙ TopologicalDerivedSections.ordinaryCohomology Yᵤ R n :=
  (Functor.rightUnitor _).symm ≪≫ DerivedComparison.rightDerivedCompIso (evaluation U R)
    (𝟭 (ModuleCat.{u} R)) (restrict U R)
    (Langlands.Sheaf.CompactSupport.globalSections (X := Yᵤ) (R := R))
    (Functor.rightUnitor _ ≪≫ evaluationIso U R) n

end Langlands.Cohomology.OpenDerivedEvaluation
