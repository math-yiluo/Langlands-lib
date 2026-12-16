import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Lie.AdjointElementStabilizer
import Langlands.GroupScheme.Lie.VectorAction
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.Rational.MaximalTorusConjugatorCaseCConjugator
import Langlands.GroupScheme.Reductive.PinningScalarCoherence
import Langlands.GroupScheme.StabilizerCenter

/-! # Identifying the adjoint fibre with the Lie-element centralizer -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
namespace Langlands.GroupScheme.Lie
open ActionStabilizer

set_option backward.isDefEq.respectTransparency false

/-- Pull the represented stabilizer back along `z`, then identify the two base changes of `G`. -/
private theorem fibre_points {S : Scheme.{u}} {G : GroupScheme S} {Z T : Over S}
    (b : SchemeAction G Z) (z : T ⟶ Z) :
    Mono (fibreInclusion b z).hom.hom ∧
      ∀ (U : Over T.left) (g : U ⟶ ((GroupScheme.baseChange T.hom).obj G).X),
        g ∈ (SubgroupFunctor.range (fibreInclusion b z)).carrier U ↔
          b.act (baseChangePointsEquiv T.hom G U g) (basePoint U ≫ z) = basePoint U ≫ z := by
  let e := Descent.pullbackComparison Z.hom z.left T.hom z.w G
  have h := ((stabilizerHom_represents b).baseChange z.left).comp_iso e
  refine ⟨h.1, fun U g => ?_⟩
  let j := Descent.pullbackTestComparison Z.hom z.left T.hom z.w U
  have hj : basePoint U ≫ z = j.hom ≫ basePoint ((Over.map z.left).obj U) := by
    apply Over.OverMorphism.ext
    exact (Category.id_comp _).symm
  have hg := Descent.pullbackComparison_points Z.hom z.left T.hom z.w G U (g ≫ e.inv.hom.hom)
  change baseChangePointsEquiv T.hom G U ((g ≫ e.inv.hom.hom) ≫ e.hom.hom.hom) = _ at hg
  simp only [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom,
    Category.comp_id] at hg
  rw [fibreInclusion, fibreHom, h.2, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_baseChange,
    hg, hj, ← SchemeAction.naturality, cancel_epi]
  rfl

private theorem affine_ext {R : CommRingCat.{u}} (T : Over (Spec R))
    {Z : Scheme.{u}} {f g : T.left ⟶ Z}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A]
      (a : (algSpec R).obj (op (CommAlgCat.of R A)) ⟶ T), a.left ≫ f = a.left ≫ g) :
    f = g := by
  refine Scheme.Cover.hom_ext T.left.affineOpenCover.openCover _ _ fun j => ?_
  let : Algebra R (T.left.affineOpenCover.X j) :=
    (Spec.preimage (T.left.affineOpenCover.f j ≫ T.hom)).hom.toAlgebra
  let a : (algSpec R).obj
      (op (CommAlgCat.of R (T.left.affineOpenCover.X j))) ⟶ T :=
    Over.homMk (T.left.affineOpenCover.f j) (Spec.map_preimage _).symm
  exact h _ a

variable {k : Type u} [CommRing k] (G : GroupScheme (Spec (CommRingCat.of k)))
  [IsAffineHom G.X.hom] (b : SchemeAction G (vectorScheme G)) (hb : RepresentsAdjoint G b)

include hb in
/-- Central elements act as the identity on the Lie scheme after arbitrary restriction. -/
theorem center_le_adjoint_kernel : center G ≤ b.kernel := by
  intro T g hg U c y
  apply Over.OverMorphism.ext
  apply affine_ext U
  intro A _ _ a
  change (a ≫ b.act (c ≫ g) y).left = (a ≫ y).left
  apply congrArg CommaMorphism.left
  rw [SchemeAction.naturality]
  obtain ⟨v, hv⟩ := (vectorPoints G A).surjective (a ≫ y)
  rw [← hv, hb]
  apply congrArg (vectorPoints G A)
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val]
  have hc : Commute (constant G (a ≫ c ≫ g)) v.toMul.val :=
    commute_of_mem_center ((center G).comp_mem _ ((center G).comp_mem a
      ((center G).comp_mem c hg))) _
  rw [hc.eq, mul_inv_cancel_right]

variable (K : Type u) [CommRing K] [Algebra k K] (X : lieKernel G K)

local notation "H" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "Tₖ" => Functor.obj (algSpec (CommRingCat.of k)) (op (CommAlgCat.of k K))
local notation "x" => vectorPoints G K (Additive.ofMul X)
local notation "Y" => MulEquiv.symm (kernelBaseChangeEquiv k K G K) X

include hb in
/-- Membership in the adjoint fibre is the adjoint equation over the original base. -/
theorem mem_adjointFibre_affine_iff (A : Type u) [CommRing A] [Algebra k A] [Algebra K A]
    [IsScalarTower k K A] (g : AffinePoints H A) :
    g ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A))) ↔
      adjoint G A (affineBaseChangeEquiv k K G A g)
          (lieKernelMapLinear G (IsScalarTower.toAlgHom k K A) (Additive.ofMul X)) =
        lieKernelMapLinear G (IsScalarTower.toAlgHom k K A) (Additive.ofMul X) := by
  let U := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A))
  let f := IsScalarTower.toAlgHom k K A
  have h : (affineBaseTestIso k K A).inv ≫ basePoint (Z := Tₖ) U =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  rw [(fibre_points b x).2 U g, ← cancel_epi (affineBaseTestIso k K A).inv,
    SchemeAction.naturality, ← Category.assoc _ (basePoint (Z := Tₖ) U) x, h,
    ← vectorPoints_naturality G f (Additive.ofMul X), hb]
  exact (vectorPoints G A).injective.eq_iff

include hb in
private theorem affine_fibre_centralizer (A : Type u) [CommRing A] [Algebra K A]
    (g : AffinePoints H A) :
    g ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A))) ↔
      g ∈ (elementCentralizer H Y).carrier
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A))) := by
  let := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  rw [mem_adjointFibre_affine_iff G b hb K X A g,
    mem_elementCentralizer_baseChange_affine_iff G Y g, MulEquiv.apply_symm_apply]

set_option maxHeartbeats 600000 in
include hb in
/-- The fibre inclusion represents the Lie-element centralizer on all test schemes. -/
theorem elementCentralizer_isRepresentedBy_fibre :
    (elementCentralizer H Y).IsRepresentedBy (fibreInclusion b x) := by
  obtain ⟨hmono, hrange⟩ := fibre_points b x
  refine ⟨hmono, SubgroupFunctor.ext fun U => Subgroup.ext fun g => ?_⟩
  constructor
  · intro hg A _ _ a
    have ha := (affine_fibre_centralizer G b hb K X A (a ≫ g)).1
      ((SubgroupFunctor.range (fibreInclusion b x)).comp_mem a hg)
    simpa only [Category.id_comp] using ha A (𝟙 _)
  · intro hg
    rw [hrange]
    apply Over.OverMorphism.ext
    apply affine_ext U
    intro A _ _ a
    change ((Over.map (Tₖ).hom).map a ≫ b.act (baseChangePointsEquiv (Tₖ).hom G U g)
      (basePoint (Z := Tₖ) U ≫ x)).left =
        ((Over.map (Tₖ).hom).map a ≫ basePoint (Z := Tₖ) U ≫ x).left
    apply congrArg CommaMorphism.left
    have ha := (affine_fibre_centralizer G b hb K X A (a ≫ g)).2
      ((elementCentralizer H Y).comp_mem a hg)
    rw [hrange, baseChangePointsEquiv_naturality] at ha
    rw [SchemeAction.naturality, ← Category.assoc _ (basePoint (Z := Tₖ) U) x, map_basePoint]
    exact ha

/-- The centre acts trivially, and each adjoint stabilizer fibre represents the
centralizer of the corresponding Lie element over its coefficient algebra. -/
theorem adjointElementStabilizer : AdjointElementStabilizerStatement.{u} := by
  intro k _ G _ b hb
  refine ⟨center_le_adjoint_kernel G b hb, ?_⟩
  intro K _ _ X
  exact ⟨elementCentralizer_isRepresentedBy_fibre G b hb K X,
    mem_adjointFibre_affine_iff G b hb K X⟩

end Langlands.GroupScheme.Lie
