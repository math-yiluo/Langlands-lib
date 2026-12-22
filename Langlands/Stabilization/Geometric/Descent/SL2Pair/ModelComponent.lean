import Langlands.Stabilization.Geometric.Descent.SL2Pair.Frame
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Centralizer
import Langlands.GroupScheme.Derived.RelativeMaximalTorusIntersection
import Langlands.GroupScheme.Derived.AnnihilationCommutativeProof
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacters
import Langlands.GroupScheme.Absolute.SolvableMaximalTorusSemidirectOfSection
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.SpecialLinearBaseChange

/-! # The derived group and localizations of the quarter-turn centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

open SingleComponent

set_option backward.isDefEq.respectTransparency false

/-- The inclusion of the second factor of the centralizer. -/
def modelDerived : factor ℚ ⟶ model ℚ := prodInr (schemeTorus (-1 : ℚ)).toGrp (factor ℚ)

theorem modelDerived_isDerived (hc : CentralizerStatement) : IsDerivedSubgroup modelDerived := by
  let := hc.2.2.1.isAffineHom
  apply isDerivedSubgroup_of_perfect_of_containsCommutators
  · exact IsClosedSubgroup.of_comp_eq_id _ (snd (schemeTorus (-1 : ℚ)).toGrp (factor ℚ))
      (CoverPreimage.prodInr_snd (schemeTorus (-1 : ℚ)).toGrp (factor ℚ))
  · exact semisimplePerfect ℚ _ (SpecialLinear.isSimplyConnected (Fin 2) ℚ).isSemisimple
  intro V x y
  let e := productPointsEquiv (schemeTorus (-1 : ℚ)).toGrp (factor ℚ) V
  rw [SubgroupFunctor.mem_range]
  refine ⟨(e (x * y * x⁻¹ * y⁻¹)).2, ?_⟩
  rw [modelDerived, prodInr, comp_homOfPoints]
  apply e.injective
  change e (e.symm (1, _)) = _
  rw [MulEquiv.apply_symm_apply]
  apply Prod.ext
  · simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv]
    have h := (isCommMonObj_iff_isMulCommutative _).mp (schemeTorus (-1 : ℚ)).comm V
    rw [h.is_comm.comm (e x).1 (e y).1, mul_inv_cancel_right, mul_inv_cancel]
  · rfl

variable (hc : CentralizerStatement)

/-- The simply connected cover of the derived group is the second factor. -/
def modelComponent : Component ℚ where
  G := model ℚ
  reductive := hc.2.2.1
  der := factor ℚ
  d := modelDerived
  derived := modelDerived_isDerived hc
  sc := factor ℚ
  π := 𝟙 _
  cover := (factorComponent ℚ).cover

variable (K : Type) [Field K] [CharZero K] [Algebra ℚ K]

local notation "b" => algebraBaseMap ℚ K

/-- The second factor over the new field, mapped to the actual scalar extension. -/
def localModelDerived : factor K ⟶ (GroupScheme.baseChange b).obj (model ℚ) :=
  (SpecialLinear.baseChangeModelIso (Fin 2) b).inv ≫ (GroupScheme.baseChange b).map modelDerived

include hc in
omit [CharZero K] in
theorem localModelDerived_isDerived : IsDerivedSubgroup (localModelDerived K) := by
  let := hc.2.2.1.isAffineHom
  have hd := (modelDerived_isDerived hc).baseChange_algebra K
  let e := (SpecialLinear.baseChangeModelIso (Fin 2) b).symm
  exact ⟨IsClosedSubgroup.iso_comp e hd.1,
    (SubgroupFunctor.range_iso_comp e _).trans hd.2⟩

/-- Local component with underlying group the actual pullback of the model. -/
def modelAt : Component K where
  G := (GroupScheme.baseChange b).obj (model ℚ)
  reductive := connectedReductiveFieldExtensionStatement ℚ K _ hc.2.2.1
  der := factor K
  d := localModelDerived K
  derived := localModelDerived_isDerived hc K
  sc := factor K
  π := 𝟙 _
  cover := (factorComponent K).cover

/-- The underlying comparison is the identity. The cover comparison is the
standard change of coefficients on determinant-one matrices. -/
def modelLocalization : ComponentLocalization (modelComponent hc) (modelAt hc K) where
  iso := Iso.refl _
  isoSC := SpecialLinear.baseChangeModelIso (Fin 2) b
  lift := by
    change (SpecialLinear.baseChangeModelIso (Fin 2) b).hom ≫ 𝟙 _ ≫ localModelDerived K =
      (GroupScheme.baseChange b).map (𝟙 _ ≫ modelDerived) ≫ 𝟙 _
    simp [localModelDerived]

private theorem trivialImage_of_factor {k : Type} [Field k] [CharZero k]
    (A : GroupScheme (Spec (CommRingCat.of k))) (ha : IsConnectedReductive A)
    (d : factor k ⟶ A) (hd : IsDerivedSubgroup d) (h : Hilbert90Statement.{0}) :
    trivialImage (⟨A, ha, factor k, d, hd, factor k, 𝟙 _, (factorComponent k).cover⟩ : Component k) := by
  intro c hcoc
  obtain ⟨g, hg⟩ := h k c hcoc.1 hcoc.2
  refine ⟨g ≫ d.hom.hom, fun σ => ?_⟩
  change (1 : barSpec k ⟶ (factor k).X) ≫ (𝟙 _ ≫ d).hom.hom =
    (g ≫ d.hom.hom) * (c σ ≫ (𝟙 _ ≫ d).hom.hom) * (galArrow σ ≫ g ≫ d.hom.hom)⁻¹
  rw [Category.id_comp, MonObj.one_comp, ← MonObj.mul_comp, hg, Category.assoc, mul_inv_cancel]

theorem modelComponent_trivialImage (h : Hilbert90Statement.{0}) :
    trivialImage (modelComponent hc) :=
  trivialImage_of_factor _ hc.2.2.1 _ (modelDerived_isDerived hc) h

theorem modelAt_trivialImage (h : Hilbert90Statement.{0}) :
    trivialImage (modelAt hc K) :=
  trivialImage_of_factor _ (modelAt hc K).reductive _ (localModelDerived_isDerived hc K) h

end Langlands.Stabilization.Geometric.Descent.SL2Pair
