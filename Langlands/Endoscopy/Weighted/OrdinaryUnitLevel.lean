import Langlands.Endoscopy.Weighted.OrdinaryCompactLevels
import Langlands.Endoscopy.Weighted.UnitBaseTransfer
import Langlands.Endoscopy.Weighted.RationalLieStabilizer

/-! # Ordinary compact levels at unit discriminant -/

noncomputable section
universe u v w a b c
open CategoryTheory AlgebraicGeometry Filter
open Langlands.GroupScheme Langlands.Plancherel Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted
open GeometricLie Nonstandard SimultaneousTransfer MulAction
open scoped RationalLie GeometricLie GroupScheme.Lie.FieldLie
attribute [local instance] actualDescentPointTop descentPointGroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- At an integral point of an integral geometric orbit, the whole maximal
compact subgroup of the representing torus is integral. -/
theorem RationalLie.IntegralOrbit.normKernel_le
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffine M.X.left]
    {N : IntegralModel ↥𝒪[F] F M} {x : RationalLie.Space M} (ho : RationalLie.IntegralOrbit N x)
    (hx : x ∈ RationalLie.lattice N) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] (i : T.toGrp ⟶ M) (hm : IsMaximalTorus i)
    (hi : (Lie.elementCentralizer M x.toMul).IsRepresentedBy i) :
    rationalCommonNormKernel T.toGrp ≤ N.integralPoints.comap (rationalPoints.map i) := by
  obtain ⟨_, _, hc, _⟩ := reductionHaar (LinearEquiv.refl ℤ _) hm.1
  apply Subgroup.map_le_iff_le_comap.mp
  refine ho.bounded x ⟨1, one_smul _ _⟩ hx _ (hc.image (continuous_rationalPointMap F i.hom.hom)) ?_
  rw [RationalLie.stabilizer_eq_elementCentralizer]
  rintro _ ⟨t, _, rfl⟩
  exact (hi.pointsEquiv _ t).property

namespace OrdinaryPlace
section Local
variable (P : OrdinaryPlace.{u,v,w,a,b,c} F)

/-- The model level inside the rational torus is always compact. -/
theorem level_le_compact : P.level ≤ P.compact := by
  have : IsClosedImmersion P.chart.ambient.hom.hom.left := P.chart.ambient_maximal.2.1
  have he : Topology.IsClosedEmbedding (rationalPoints.map P.chart.ambient) :=
    isClosedEmbedding_rationalPointMap F P.chart.ambient.hom.hom
  exact compactSubgroup_le_rationalCommonNormKernel P.chart.T.toGrp _
    (he.isCompact_preimage P.C.B.isCompact_integralPoints_localField)

/-- Detect integrality of torus elements in the Levi and then map into the
ambient model. -/
theorem level_eq_of_integralOrbit (A : P.C.ToralModel)
    (ho : RationalLie.IntegralOrbit A.levi (P.U.y P.b))
    (hx : P.U.ambientBaseVector P.b ∈ RationalLie.lattice P.C.B) : P.level = P.compact := by
  refine le_antisymm P.level_le_compact ?_
  have h := ho.normKernel_le ((A.mem_lattice_iff _).mpr hx) P.chart.j P.chart.hm P.chart.hj
  intro t ht
  have hmem : rationalPoints.map P.chart.j t ∈ A.levi.integralPoints := h ht
  change rationalPoints.map (P.chart.j ≫ P.C.i) t ∈ P.C.B.integralPoints
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
    A.inclusion.map_mem_integralPoints hmem

/-- Good reduction in the Levi suffices for equality of the two levels. -/
theorem level_eq_of_unit (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card P.D.datum.weylGroup) (h : P.U.Integral)
    (hr : ∀ i ∈ P.S, ∀ j ∈ P.S, P.D.datum.reflectionPerm i j ∈ P.S)
    (hb : P.b ∈ P.U.unitBaseLocus)
    (hx : P.U.ambientBaseVector P.b ∈ RationalLie.lattice P.C.B) : P.level = P.compact := by
  obtain ⟨A⟩ := P.C.exists_toralModel h.pinning
  obtain ⟨hi, hu⟩ := (P.U.mem_unitBaseLocus_iff P.chart.hx).mp hb
  exact P.level_eq_of_integralOrbit A (P.U.integralOrbit_of_unit p hw h hr A P.chart.hx hi hu) hx

end Local

variable {V : Type u} {F : V → Type u} [∀ i, Field (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, IsNonarchimedeanLocalField (F i)]
  (P : ∀ i, OrdinaryPlace.{u,v,w,a,b,c} (F i))

theorem cofinite_level (p : ℕ) [Fact p.Prime] [∀ i, CharP (F i) p]
    (hw : ∀ i, ¬ p ∣ Nat.card (P i).D.datum.weylGroup) (h : ∀ i, (P i).U.Integral)
    (hr : ∀ i, ∀ j ∈ (P i).S, ∀ k ∈ (P i).S, (P i).D.datum.reflectionPerm j k ∈ (P i).S)
    (hb : ∀ᶠ i in cofinite, (P i).b ∈ (P i).U.unitBaseLocus)
    (hx : ∀ᶠ i in cofinite, (P i).U.ambientBaseVector (P i).b ∈ RationalLie.lattice (P i).C.B) :
    ∀ᶠ i in cofinite, (P i).compact ≤ (P i).level := by
  filter_upwards [hb, hx] with i hi hxi
  exact ((P i).level_eq_of_unit p (hw i) (h i) (hr i) hi hxi).ge

/-- The rational restricted product using the maximal compact norm kernels. -/
abbrev normAdeles := RestrictedProduct (fun i => (P i).rational) (fun i => (P i).compact) cofinite

/-- Change the defining levels of the restricted product without changing
any coordinate. -/
def normEquiv (hs : ∀ᶠ i in cofinite, (P i).compact ≤ (P i).level) :
    adeles P ≃* normAdeles P where
  toFun x := RestrictedProduct.mk (fun i => x i)
    (x.property.mono fun i hi => (P i).level_le_compact hi)
  invFun x := RestrictedProduct.mk (fun i => x i)
    ((hs.and x.property).mono fun _ hi => hi.1 hi.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem normEquiv_apply (hs : ∀ᶠ i in cofinite, (P i).compact ≤ (P i).level)
    (x : adeles P) (i : V) : normEquiv P hs x i = x i := rfl

theorem normEquiv_compact (hs : ∀ᶠ i in cofinite, (P i).compact ≤ (P i).level) :
    normEquiv P hs '' (compactAdeles P : Set (adeles P)) =
      {x : normAdeles P | ∀ i, x i ∈ (P i).compact} := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun hx => ⟨(normEquiv P hs).symm x, hx, (normEquiv P hs).apply_symm_apply x⟩

end OrdinaryPlace
end Langlands.Endoscopy.Weighted
