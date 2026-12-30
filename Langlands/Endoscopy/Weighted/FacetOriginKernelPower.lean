import Langlands.Endoscopy.Weighted.FacetOriginModel
import Langlands.GroupScheme.IntegralModel.KernelPower

/-! # Powers of conjugated Galois translates of the reduction kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology IsLocalRing
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Endoscopy.Weighted.Facet

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
section Galois
variable (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Galois action followed by inner conjugation on sections of the generic base change. -/
def galoisConjSections (σ : Gal(K/F)) (a : GeometricLie.Points K G) :
    rationalPoints (extG G) →* rationalPoints (extG G) :=
  (sectionsEquiv G).toMonoidHom.comp ((MulAut.conj a).toMonoidHom.comp
    ((Lie.affineMap G σ.toAlgHom).comp (sectionsEquiv G).symm.toMonoidHom))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sections_eq_baseChange (z : rationalPoints (extG G)) :
    (sectionsEquiv G).symm z = GaloisPointComparison.baseChangeCoeffEquiv F K G z := by
  apply Over.OverMorphism.ext
  change (Lie.affineBaseChangeEquiv F K G K
    (AffineWeil.sectionsCoeffEquiv K (extG G) z)).left =
    (GaloisPointComparison.baseChangeCoeffEquiv F K G z).left
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left,
    GaloisPointComparison.baseChangeCoeffEquiv_left]

variable [IsAffine G.X.left]

local instance spectralNormed : NontriviallyNormedField K := sepClosureNormedField F
local instance extTopology : TopologicalSpace (rationalPoints (extG G)) :=
  rationalPointTopology K (extG G).X

private theorem continuous_galois_field (σ : Gal(K/F)) : Continuous σ := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro b c
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (spectralNorm_eq_of_equiv σ (b-c)).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem continuous_conj_action {L : Type u} [Field L] [Algebra F L]
    [TopologicalSpace L] [IsTopologicalRing L]
    (σ : Gal(L/F)) (hc : Continuous σ) (a : GeometricLie.Points L G)
    (e : rationalPoints (GaloisPointComparison.baseChanged F L G) ≃* GeometricLie.Points L G)
    (he : e = GaloisPointComparison.baseChangeCoeffEquiv F L G) :
    letI : TopologicalSpace (rationalPoints (GaloisPointComparison.baseChanged F L G)) :=
      rationalPointTopology L (GaloisPointComparison.baseChanged F L G).X
    Continuous fun z => e.symm (a * (σ • e z) * a⁻¹) := by
  let : TopologicalSpace (GeometricLie.Points L G) := G.affinePointsTopologicalSpace _
  let : IsTopologicalGroup (GeometricLie.Points L G) := G.affinePointsIsTopologicalGroup _
  let : TopologicalSpace (rationalPoints (GaloisPointComparison.baseChanged F L G)) :=
    rationalPointTopology L (GaloisPointComparison.baseChanged F L G).X
  let E := GaloisPointComparison.baseChangeCoeffContinuousMulEquiv F L G
  have hc' : Continuous (fun z : GeometricLie.Points L G => σ • z) :=
    G.continuous_affinePointMap (CommAlgCat.ofHom σ.toAlgHom) hc
  subst e
  exact E.symm.continuous.comp ((continuous_const.mul (hc'.comp E.continuous)).mul continuous_const)

theorem continuous_galoisConjSections (σ : Gal(K/F)) (a : GeometricLie.Points K G) :
    Continuous (galoisConjSections G σ a) :=
  continuous_conj_action G σ (continuous_galois_field σ) a (sectionsEquiv G).symm
    (MulEquiv.ext (sections_eq_baseChange G))

end Galois

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P} {S : SplitChart R k}

/-- A conjugated Galois translate of a section of trivial reduction, if integral,
has reduction killed by a power of the residue characteristic. -/
theorem Chart.OriginModel.reduce_pow_eq_one_of_conj_galois (M : C.OriginModel S)
    (σ : Gal(K/F)) (a : GeometricLie.Points K C.G) (x y : M.model.integralSections)
    (hy : (sectionsEquiv C.G).symm (M.model.integralPointMap y) =
      a * (σ • (sectionsEquiv C.G).symm (M.model.integralPointMap x)) * a⁻¹)
    (hx : M.reduce x = 1) : ∃ n : ℕ, M.reduce y ^ (ringChar k ^ n) = 1 := by
  let : NontriviallyNormedField K := sepClosureNormedField F
  let : IsAffine (extG C.G).X.left := by
    change IsAffine (Limits.pullback C.G.X.hom (algebraBaseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints (extG C.G)) := rationalPointTopology K (extG C.G).X
  have hp : (ringChar k : sepClosureIntegers F) ∈ maximalIdeal (sepClosureIntegers F) := by
    apply (residue_eq_zero_iff _).mp
    apply B.extensionIntegersResidue.injective
    rw [map_zero, map_natCast, map_natCast]
    exact CharP.cast_eq_zero _ (ringChar k)
  have hx' : M.model.reduction x = 1 := (MulEquiv.map_eq_one_iff M.special).mp hx
  let f := galoisConjSections C.G σ a
  have hf : Continuous f := continuous_galoisConjSections C.G σ a
  have he : f (M.model.integralPointMap x) = M.model.integralPointMap y :=
    (sectionsEquiv C.G).toEquiv.eq_symm_apply.mp hy.symm
  have hm (b : sepClosureIntegers F) : b ∈ maximalIdeal (sepClosureIntegers F) ↔
      ‖algebraMap (sepClosureIntegers F) K b‖ < 1 := by
    rw [Valuation.mem_maximalIdeal_iff (v := sepClosureValuation F)]
    exact NNReal.coe_lt_coe.symm
  have hi (b : sepClosureIntegers F) : ‖algebraMap (sepClosureIntegers F) K b‖ ≤ 1 :=
    NNReal.coe_le_coe.mpr b.property
  obtain ⟨n, hn⟩ := M.model.kernel_pow_map M.model Topology.IsInducing.subtypeVal hi hm hp f hf x y he hx'
  refine ⟨n, ?_⟩
  change M.special (M.model.reduction y) ^ (ringChar k ^ n) = 1
  rw [← map_pow, hn, map_one]

end Langlands.Endoscopy.Weighted.Facet
