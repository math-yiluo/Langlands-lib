import Langlands.Endoscopy.Weighted.LeadingFaceOrbit
import Langlands.Endoscopy.Weighted.CoverAgreement

/-! # Stabilizers and normalized orbit measures on face Levis -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}
open scoped GeometricLie

local notation "Ω" => SeparableClosure F
namespace Inherited

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {o : Y.LeadingInput d Z} {w₀ : ToralPoint D ℚ}

/-- The remaining roots are all nonzero on the residual vector, in the
geometric torus specified by the leading centralizer. -/
theorem Centralized.regular_y {u : Transport (remainingRoots R Z) k}
    (H : Centralized o u w₀) : H.H.M.RegularIn (remainingRoots R Z) H.y := by
  obtain ⟨_, X₀, h, _, hx⟩ := o.toral
  refine ⟨B.geometricPoint X₀, H.h⁻¹, ?_, ?_⟩
  · intro a
    change (X₀ (D.datum.root a) : Ω) ≠ 0
    exact fun he => h.regular a a.property (Subtype.ext he)
  · have he : (GeometricLie.extend Ω H.H.M.G H.y).val =
        (H.H.M.rechart H.h).expand (B.geometricPoint X₀, 0) := by
      have : Mono H.i.hom.hom := H.levi_closed.mono_overHom
      apply Lie.targetMapLinear_injective H.i Ω
      rw [H.torus, ← hx, ← H.residual]
      exact lieKernelHomLinear_map H.i (Algebra.ofId F Ω) H.y
    rw [he, Chart.rechart_expand, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl

namespace Parabolic

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩

variable (J : Y.Parabolic T q) (z : RationalLie.Space Y.M.G)
  (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
    (rationalPoints.map Y.i).range)

/-- The ambient vector is the image of the face vector. -/
theorem map_point : Lie.targetMapLinear J.l F (J.point z) = Lie.targetMapLinear Y.i F z := by
  rw [point, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, J.inclusion]

theorem mem_centralizer_iff (x : rationalPoints J.L.G) : x ∈ J.centralizer z ↔
    rationalPoints.map J.l x ∈ stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) := by
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  rw [← J.map_point z, centralizer, mem_stabilizer_iff, mem_stabilizer_iff, ← GeometricLie.target_smul]
  exact (Lie.targetMapLinear_injective J.l F).eq_iff.symm

private theorem map_comp_apply (x : rationalPoints Y.M.G) :
    rationalPoints.map J.l (rationalPoints.map J.j x) = rationalPoints.map Y.i x := by
  rw [← J.inclusion]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

include hz in
theorem centralizer_le : J.centralizer z ≤ (rationalPoints.map J.j).range := by
  intro x hx
  obtain ⟨m, hm⟩ := hz ((J.mem_centralizer_iff z x).mp hx)
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  refine ⟨m, ?_⟩
  change m ≫ J.j.hom.hom = x
  apply (cancel_mono J.l.hom.hom).mp
  exact (J.map_comp_apply m).trans hm

include hz in
theorem map_centralizer : (J.centralizer z).map (rationalPoints.map J.l) =
    stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (J.mem_centralizer_iff z x).mp hx
  · intro x hx
    obtain ⟨m, rfl⟩ := hz hx
    refine ⟨rationalPoints.map J.j m, ?_, J.map_comp_apply m⟩
    apply (J.mem_centralizer_iff z _).mpr
    rwa [J.map_comp_apply]

/-- Identify the stabilizer in the face Levi with the ambient stabilizer
via the given closed embedding. -/
def centralizerEquiv (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
    (rationalPoints.map Y.i).range) : J.centralizer z ≃ₜ*
    stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsClosedImmersion J.l.hom.hom.left := J.restricts.closed
  exact RationalLie.subgroupEquiv _ (isClosedEmbedding_rationalPointMap F J.l.hom.hom).isEmbedding
    (J.map_centralizer z hz)

include hz in
/-- Transport the Haar measure normalized by the largest compact subgroup
and form the quotient using the model Haar measure of the Levi. -/
theorem exists_orbitMeasure (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z)) :
    ∃ mL : OrbitMeasure J.model (J.point z), mL.dt = m.dt.map (J.centralizerEquiv z hz).symm := by
  let f := J.centralizerEquiv z hz
  let dt := m.dt.map f.symm
  have : dt.IsHaarMeasure := f.symm.isHaarMeasure_map m.dt
  have : dt.IsMulRightInvariant := isMulRightInvariant_map f.symm m.dt
  have h : RationalLie.CompactUnit dt := RationalLie.CompactUnit.map m.standard f.symm
  obtain ⟨ν, hν⟩ := RationalLie.quotient_exists J.L.redG (RationalLie.groupHaar J.model) (J.point z) dt
  exact ⟨{ dt := dt, standard := h, ν := ν, compatible := hν }, rfl⟩

theorem exists_unipotentHaar : ∃ du : Measure (rationalPoints J.U), du.IsHaarMeasure := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_t2Space F J.U
  have := rationalPoint_locallyCompactSpace F J.U
  exact ⟨Measure.haar, inferInstance⟩

end Parabolic
end Inherited
end Langlands.Endoscopy.Weighted.Facet
