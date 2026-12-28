import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.Endoscopy.Weighted.FacetLeviMass
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FacetHeightLaw
import Langlands.Endoscopy.Weighted.FacetGaloisBound

/-! # Computing position masses by indices in the full fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- A Haar mass relative to a compact open subgroup uses the two indices
of the intersection, even when neither subgroup contains the other. -/
theorem real_eq_relIndex_div_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) [dg.IsMulLeftInvariant] (B K : Subgroup G)
    (hBo : IsOpen (B : Set G)) (hBc : IsCompact (B : Set G))
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    : dg.real K = (B.relIndex K : ℝ) / K.relIndex B * dg.real B := by
  have hI : IsOpen ((B ⊓ K : Subgroup G) : Set G) := hBo.inter hKo
  have h₁ := Haar.relIndex_mul_measure dg K (B ⊓ K) hKc hKo hI inf_le_right
  have h₂ := Haar.relIndex_mul_measure dg B (B ⊓ K) hBc hBo hI inf_le_left
  rw [Subgroup.inf_relIndex_right] at h₁
  rw [Subgroup.inf_relIndex_left] at h₂
  apply_fun ENNReal.toReal at h₁ h₂
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h₁ h₂
  have : (K.subgroupOf B).FiniteIndex := Haar.finiteIndex_subgroupOf_compact_open B K hBc hKo
  have hn : (K.relIndex B : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show (K.subgroupOf B).index ≠ 0 from Subgroup.FiniteIndex.index_ne_zero)
  rw [Measure.real, Measure.real, ← h₁, ← h₂, ← mul_assoc, div_mul_cancel₀ _ hn]

theorem real_eq_relIndex_div {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) [dg.IsMulLeftInvariant] (B K : Subgroup G)
    (hBo : IsOpen (B : Set G)) (hBc : IsCompact (B : Set G))
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hdg : dg B = 1) : dg.real K = (B.relIndex K : ℝ) / K.relIndex B := by
  rw [real_eq_relIndex_div_mul dg B K hBo hBc hKo hKc, Measure.real, hdg,
    ENNReal.toReal_one, mul_one]

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G

namespace Inherited

theorem At.volume_eq_relIndex_div (U : Y.At Z) : U.volume =
    ((Y.C.fixer v₀).relIndex (Y.C.fixer v) : ℝ) / (Y.C.fixer v).relIndex (Y.C.fixer v₀) := by
  have h₀ : Y.C.fixer v₀ = Y.base.model.integralPoints :=
    Subgroup.ext fun g => (Y.base.points g).symm
  have hv : Y.C.fixer v = U.compact.K := Subgroup.ext fun g => (U.full g).symm
  rw [h₀, hv]
  exact real_eq_relIndex_div (RationalLie.groupHaar Y.base.model) _ _
    Y.base.model.isOpen_integralPoints_localField Y.base.model.isCompact_integralPoints_localField
    U.compact.isOpen U.compact.isCompact (RationalLie.groupHaar_self Y.base.model)

namespace Parabolic

variable (J : Y.Parabolic T q) (U : Y.At Z)

/-- Compute the Levi mass directly in the preimages of the two full fixers. -/
theorem leviMass_eq_relIndex_div : J.leviMass U 1 =
    let K := fun w => (Y.C.fixer w).comap (rationalPoints.map J.l)
    ((K v₀).relIndex (K v) : ℝ) / (K v).relIndex (K v₀) := by
  have h₀ : (Y.C.fixer v₀).comap (rationalPoints.map J.l) = J.model.integralPoints := by
    rw [J.compact, show Y.C.fixer v₀ = Y.base.model.integralPoints from
      Subgroup.ext fun g => (Y.base.points g).symm]
  have hv : Y.C.fixer v = U.compact.K := Subgroup.ext fun g => (U.full g).symm
  have : IsClosedImmersion J.l.hom.hom.left := J.restricts.closed
  have he : Topology.IsClosedEmbedding (rationalPoints.map J.l) :=
    isClosedEmbedding_rationalPointMap F J.l.hom.hom
  simp only [leviMass, inv_one, one_mul, mul_one, h₀, hv]
  exact real_eq_relIndex_div (RationalLie.groupHaar J.model) J.model.integralPoints
    (U.compact.K.comap (rationalPoints.map J.l)) J.model.isOpen_integralPoints_localField
    J.model.isCompact_integralPoints_localField (U.compact.isOpen.preimage he.continuous)
    (he.isCompact_preimage U.compact.isCompact) (RationalLie.groupHaar_self J.model)

/-- If the displacement vanishes on the ambient roots, the Levi mass is one. -/
theorem leviMass_eq_one_of_root_eq (h : ∀ a : R, v (D.datum.root a) = v₀ (D.datum.root a)) :
    J.leviMass U 1 = 1 := by
  have hB := (Y.C.splitBound_eq_iff (v := v₀) (w := v)).mpr h
  have hK : {l | (1 : rationalPoints Y.C.G)⁻¹ * rationalPoints.map J.l l * 1 ∈ U.compact.K} =
      (J.model.integralPoints : Set (rationalPoints J.L.G)) := by
    ext l
    simp only [Set.mem_ofPred_eq, inv_one, one_mul, mul_one, U.full, J.compact,
      SetLike.mem_coe, Subgroup.mem_comap, Y.base.points, Chart.Fixes, hB]
  rw [leviMass, hK, Measure.real, RationalLie.groupHaar_self, ENNReal.toReal_one]

end Parabolic
end Inherited
end Langlands.Endoscopy.Weighted.Facet
