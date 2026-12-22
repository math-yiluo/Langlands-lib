import Langlands.Endoscopy.Weighted.LocalFaceRow
import Langlands.Endoscopy.Weighted.QuotientUnitTransport
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof

/-! # Comparing two presentations of one normalized cell integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open ActionOrbital LeviDescentActual
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u i j k i' j' k'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {M : IntegralModel ↥𝒪[F] F G}
    {χ ψ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}

local notation "L₁" => M.cellLevi χ
local notation "L₂" => M.cellLevi ψ
local notation "ι₁" => rationalPoints.map (M.cellLeviHom χ)
local notation "ι₂" => rationalPoints.map (M.cellLeviHom ψ)

/-- Continuous equivalence of the point groups of isomorphic cell Levis. -/
def cellPointsEquiv {L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine L.X.left] [IsAffine R.X.left] (f : L ≅ R) : rationalPoints L ≃ₜ* rationalPoints R where
  toFun := rationalPoints.map f.hom
  invFun := rationalPoints.map f.inv
  left_inv := by
    intro g
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      f.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  right_inv := by
    intro g
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      f.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  map_mul' := map_mul (rationalPoints.map f.hom)
  continuous_toFun := continuous_rationalPointMap F f.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F f.inv.hom.hom

/-- The quotient mass of the ambient integral subgroup at an orbit. -/
def orbitUnitMass (M : IntegralModel ↥𝒪[F] F G) {z : Space G}
    (q : Measure (LeftQuotient (stabilizer (rationalPoints G) z))) : ℝ≥0∞ :=
  q (leftQuotientMap _ '' (M.integralPoints : Set (rationalPoints G)))

omit [LocallyOfFiniteType G.X.hom] in
theorem orbitUnitMass_at {y z : Space G} (e : y = z)
    (q : Measure (LeftQuotient (stabilizer (rationalPoints G) z))) :
    orbitUnitMass M (measureAt e q) = orbitUnitMass M q := by subst z; rfl

namespace CellRow

variable {A : CellRow.{u,i,j,k} M χ} {B : CellRow.{u,i',j',k'} M ψ}
    {a : A.C} {b : B.C} {m : A.row.Measures} {n : B.row.Measures}

theorem Comparison.unit_mass {z : Space G} (e : A.image a = z)
    (q : Measure (LeftQuotient (stabilizer (rationalPoints G) z)))
    (D : A.Comparison a m (measureAt e q)) :
    m.dt a (Subtype.val ⁻¹' ((ι₁) ⁻¹' M.integralPoints)) * orbitUnitMass M q = 1 := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField D.group D.special
  rw [← orbitUnitMass_at e q]
  refine unit_mass_mul_quotient D.closed D.compatible M.integralPoints
    M.isOpen_integralPoints_localField D.mass (m.dt a)
    (fun h => ⟨(ι₁) h.val, D.stabilizer_eq.le ⟨h.val, h.2, rfl⟩⟩) ?_ D.push
  have hc : Continuous (ι₁) := continuous_rationalPointMap F (M.cellLeviHom χ).hom.hom
  exact ((hc.comp continuous_subtype_val).subtype_mk _).measurable

omit [LocallyOfFiniteType G.X.hom] in
theorem mem_stabilizer_map (x : rationalPoints (L₁)) :
    (ι₁) x ∈ A.T a ↔ x ∈ A.S a := by
  have : Mono (M.cellLeviHom χ).hom.hom := (M.isRepresentedBy_cellLeviHom χ).1
  rw [mem_stabilizer_iff, mem_stabilizer_iff, image, smul_targetMapLieHom]
  exact (Lie.targetMapLinear_injective (M.cellLeviHom χ) F).eq_iff

theorem orbit_test_map (x : rationalPoints (L₁)) :
    orbitFunction A.row.G (A.row.point a) (unitTest A.row.U) (Quotient.mk _ x) =
      unitTest (lattice M) (((ι₁) x)⁻¹ • A.image a) := by
  rw [← map_inv, image, smul_targetMapLieHom]
  change unitTest (Lie.targetMapLieHom (M.cellLeviHom χ) F ⁻¹' lattice M)
    ((x⁻¹ : A.row.G) • A.row.point a) = _
  simp only [unitTest, Set.indicator, Set.mem_preimage]
  rfl

/-- Compare the terms when the ambient representatives and quotient agree.
The real vertex data need only give the same scalar weight at matched points. -/
theorem term_eq_of_presentation (f : (L₁) ≅ (L₂))
    (hf : f.hom ≫ M.cellLeviHom ψ = M.cellLeviHom χ)
    {z : Space G} (ha : A.image a = z) (hb : B.image b = z)
    (q : Measure (LeftQuotient (stabilizer (rationalPoints G) z)))
    (D : A.Comparison a m (measureAt ha q)) (E : B.Comparison b n (measureAt hb q))
    (hw : ∀ x y, (ι₁) x = (ι₂) y → arthurWeight A.dv (A.Y a (Quotient.mk _ x)) =
      arthurWeight B.dv (B.Y b (Quotient.mk _ y))) :
    A.row.term m a = B.row.term n b := by
  let e := cellPointsEquiv f
  have he (x) : (ι₂) (e x) = (ι₁) x := by
    change (ι₂) (rationalPoints.map f.hom x) = _
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hf]
  have hs (x) : e x ∈ B.S b ↔ x ∈ A.S a := by
    rw [← mem_stabilizer_map, ← mem_stabilizer_map, he]
    unfold T
    rw [ha, hb]
  let := rationalPoint_locallyCompactSpace F (L₂)
  let := rationalPoint_secondCountableTopology F (L₂)
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField E.group E.special
  let P := (unitQuotientEquiv e hs).toMeasurableEquiv
  have hp : MeasurePreserving P (m.ν a) (n.ν b) := by
    have : (m.dt a).IsHaarMeasure := m.haar a
    have : (n.dt b).IsHaarMeasure := n.haar b
    have : (m.dt a).IsMulRightInvariant := m.right a
    have : (n.dt b).IsMulRightInvariant := n.right b
    refine unitQuotientEquiv_preserves (dg := A.dl) (dj := B.dl) (dh := m.dt a)
      (dt := n.dt b) e hs (B.closed b) (m.compatible a) (n.compatible b)
      ((ι₁) ⁻¹' M.integralPoints) ((ι₂) ⁻¹' M.integralPoints) (open_level (M := M) (χ := ψ))
      ?_ A.mass B.mass (orbitUnitMass M q) (D.unit_mass ha q) (E.unit_mass hb q)
    ext g
    simp only [Set.mem_preimage, he]
  let φ : Space (L₁) ≃ₗ⁅F⁆ Space (L₂) :=
    { Lie.targetEquiv f F with map_lie' := fun {x y} => Lie.targetMapLinear_lie f.hom x y }
  have hpt : φ (A.point a) = B.point b := by
    have : Mono (M.cellLeviHom ψ).hom.hom := (M.isRepresentedBy_cellLeviHom ψ).1
    apply Lie.targetMapLinear_injective (M.cellLeviHom ψ) F
    change Lie.targetMapLinear (M.cellLeviHom ψ) F (Lie.targetMapLinear f.hom F _) = _
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, hf]
    exact ha.trans hb.symm
  have hd : lieDiscriminant F (B.row.point b) = lieDiscriminant F (A.row.point a) := by
    change lieDiscriminant F (B.point b) = lieDiscriminant F (A.point a)
    rw [← hpt, LeviDiscriminant.lieDiscriminant_lieEquiv]
  unfold LieSumData.term weightedLieIntegral lieDiscriminantFactor arthurIntegral
  rw [hd]
  congr 1
  refine Eq.trans ?_ (hp.integral_comp' (arthurIntegrand B.dv (B.Y b)
    (orbitFunction B.row.G (B.row.point b) (unitTest B.row.U))))
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  refine Quotient.inductionOn t fun g => ?_
  have ht : orbitFunction A.row.G (A.row.point a) (unitTest A.row.U) (Quotient.mk _ g) =
      orbitFunction B.row.G (B.row.point b) (unitTest B.row.U) (Quotient.mk _ (e g)) := by
    rw [orbit_test_map, orbit_test_map, ha, hb, he]
  exact congrArg₂ (· * ·) (congrArg Complex.ofReal (hw g (e g) (he g).symm)) ht

end CellRow
end Langlands.Endoscopy.Weighted.RationalLie
