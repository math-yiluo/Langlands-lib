import Langlands.Endoscopy.Weighted.CellTermEquiv
import Langlands.Endoscopy.Weighted.CoverAgreement

/-! # The standard centralizer measure on a Levi face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace RationalLie

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {M : IntegralModel ↥𝒪[F] F G}
    {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
    {B : CellRow.{u,i,j,k} M χ} {c : B.C} {m : B.row.Measures}

namespace CellRow.Comparison

/-- The inclusion of the face Levi identifies the two stabilizers. -/
def stabilizerIso {q : Measure (LeftQuotient (B.T c))} (A : B.Comparison c m q) :
    B.S c ≃ₜ* B.T c := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsClosedImmersion (M.cellLeviHom χ).hom.hom.left := M.cellLeviHom_closed χ
  exact subgroupEquiv (rationalPoints.map (M.cellLeviHom χ))
    (isClosedEmbedding_rationalPointMap F (M.cellLeviHom χ).hom.hom).isEmbedding A.stabilizer_eq

/-- The ambient quotient and unit mass already determine the stabilizer measure. -/
theorem map_stabilizer (t : OrbitMeasure (groupHaar M) (B.T c))
    (A : B.Comparison c m t.ν) : (m.dt c).map A.stabilizerIso = t.dh := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  let : LocallyCompactSpace (B.T c) := t.closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology (B.T c) :=
    t.closed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  have hu := M.isOpen_integralPoints_localField
  have : (m.dt c).IsHaarMeasure := m.haar c
  refine map_haar_of_unit_mul A.stabilizerIso (m.dt c) t.dh (Subtype.val ⁻¹' M.integralPoints)
    (hu.preimage continuous_subtype_val).measurableSet (orbitUnitMass M t.ν)
    (A.unit_mass rfl t.ν) ?_
  exact (t.compat.measure_openSubgroup_eq_mul t.closed ⟨M.integralPoints, hu⟩).symm.trans
    (groupHaar_self M)

theorem compactUnit (t : OrbitMeasure (groupHaar M) (B.T c))
    (A : B.Comparison c m t.ν) (ht : CompactUnit t.dh) : CompactUnit (m.dt c) := by
  let f := A.stabilizerIso
  have h := ht.map f.symm
  have hf : Measurable (f : B.S c → B.T c) := f.continuous.measurable
  have hg : Measurable (f.symm : B.T c → B.S c) := f.symm.continuous.measurable
  rw [← A.map_stabilizer t, Measure.map_map hg hf,
    show f.symm ∘ f = id from funext f.symm_apply_apply, Measure.map_id] at h
  exact h

end CellRow.Comparison

theorem compactUnit_orbitAt {z y : Space G} (e : y = z)
    (t : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) z)) (ht : CompactUnit t.dh) :
    CompactUnit (orbitAt e t).dh := by
  subst z
  exact ht

end RationalLie

namespace LocalLieFamily

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)

/-- Standard normalization passes to the descended family on every face. -/
theorem faceMeasures_standard (hu : U.Standard) : (U.faceMeasures h ν hs b).Standard := by
  intro c
  let t := orbitAt (U.facePoint_image h ν hs b c) (U.ambientMeasure b c)
  have ht : CompactUnit t.dh := compactUnit_orbitAt _ _ (hu b c)
  have hA : Nonempty ((U.faceRow h ν hs b).Comparison c (U.faceMeasures h ν hs b) t.ν) := by
    unfold t
    rw [orbitAt_quotient]
    exact (U.exists_faceMeasures h ν hs b).choose_spec c
  exact hA.some.compactUnit t ht

end LocalLieFamily
end Langlands.Endoscopy.Weighted
