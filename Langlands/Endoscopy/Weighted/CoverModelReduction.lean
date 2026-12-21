import Langlands.Endoscopy.Weighted.CoverNormalization
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisProof
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.Torus.FixedSubgroupSmoothAlgebraBridge

/-! # Reduction on a smooth affine integral model in section coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie.ModelReduction

open GroupScheme CentralProjection SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] actualDescentPointTop

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : LocalFieldIntegralModel F G)

/-- Integral sections identify with their image in the generic rational points. -/
def sections : M.integralSections ≃* M.integralPoints :=
  MonoidHom.ofInjective M.integralPointMap_injective

@[simp] theorem sections_val (x : M.integralSections) :
    (sections M x).val = M.integralPointMap x := rfl

@[simp] theorem sections_symm_val (x : M.integralPoints) :
    M.integralPointMap ((sections M).symm x) = x.val :=
  congrArg Subtype.val ((sections M).apply_symm_apply x)

/-- Detect the first congruence subgroup on sections. -/
theorem first_iff (x : M.integralSections) :
    M.integralPointMap x ∈ M.congruenceSubgroup ↔ M.reduction x = 1 := by
  rw [M.mem_congruenceSubgroup]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← M.integralPointMap_injective he]
  · exact fun h => ⟨x, h, rfl⟩

/-- Reduction on the actual subgroup, written in affine special-fibre coordinates. -/
def reduce : M.integralPoints →* Lie.AffinePoints M.specialFibre 𝓀[F] :=
  (AffineWeil.sectionsCoeffEquiv 𝓀[F] M.specialFibre).toMonoidHom.comp
    (M.reduction.comp (sections M).symm.toMonoidHom)

@[simp] theorem reduce_sections (x : M.integralSections) :
    reduce M (sections M x) = AffineWeil.sectionsCoeffEquiv 𝓀[F] M.specialFibre (M.reduction x) := by
  simp only [reduce, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

theorem reduce_eq_one (x : M.integralPoints) :
    reduce M x = 1 ↔ x.val ∈ M.congruenceSubgroup := by
  obtain ⟨y, rfl⟩ := (sections M).surjective x
  rw [reduce_sections, sections_val, first_iff, map_eq_one_iff _
    (AffineWeil.sectionsCoeffEquiv 𝓀[F] M.specialFibre).injective]

/-- Both coefficient rings use the same smooth coordinate algebra. -/
theorem coordinates (h : Smooth M.group.X.hom) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra ↥𝒪[F] A),
      Algebra.FormallySmooth ↥𝒪[F] A ∧
      ∃ (e : M.integralPoints ≃ (A →ₐ[↥𝒪[F]] ↥𝒪[F]))
        (d : Lie.AffinePoints M.specialFibre 𝓀[F] ≃ (A →ₐ[↥𝒪[F]] ↥𝒪[F] ⧸ 𝓂[F])),
        ∀ g, d (reduce M g) = (Ideal.Quotient.mkₐ ↥𝒪[F] 𝓂[F]).comp (e g) := by
  have := M.affine
  have := Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth M.group
  let e := (sections M).symm.toEquiv.trans
    ((AffineWeil.sectionsCoeffEquiv ↥𝒪[F] M.group).toEquiv.trans
      (Lie.pointCoordinates M.group (A := ↥𝒪[F])))
  let d := (affinePointsBaseChangeMulEquiv ↥𝒪[F] 𝓀[F] 𝓀[F] M.group).symm.toEquiv.trans
    (Lie.pointCoordinates M.group (A := 𝓀[F]))
  refine ⟨Lie.coordinateAlgebra M.group, inferInstance, inferInstance, inferInstance, e, d, ?_⟩
  intro g
  obtain ⟨x, rfl⟩ := (sections M).surjective g
  rw [reduce_sections]
  have hx := AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom ↥𝒪[F] M.group 𝓀[F] x
  change AffineWeil.sectionsCoeffEquiv 𝓀[F] M.specialFibre (M.reduction x) = _ at hx
  rw [hx]
  let c := AffineWeil.sectionsCoeffEquiv ↥𝒪[F] M.group
  let b := affinePointsBaseChangeMulEquiv ↥𝒪[F] 𝓀[F] 𝓀[F] M.group
  change Lie.pointCoordinates M.group (b.symm (b _)) =
    (Ideal.Quotient.mkₐ ↥𝒪[F] 𝓂[F]).comp
      (Lie.pointCoordinates M.group (c ((sections M).symm (sections M x))))
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact Lie.pointCoordinates_naturality M.group (Algebra.ofId ↥𝒪[F] 𝓀[F]) (c x)

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Package the integral model using its actual topology, subgroups and reduction. -/
def ofSmooth (h : Smooth M.group.X.hom) : ModelReduction M := by
  have := isAffine_of_isAffineHom G.X.hom
  obtain ⟨hK, hU, hfirst, -⟩ := LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof F G M
  have hV : IsOpen (M.congruenceSubgroup : Set (rationalPoints G)) := by
    have ho := (hfirst 1).2.1
    rw [M.congruenceSubgroupAt_one] at ho
    exact ho
  let g : SmoothReduction 𝓂[F] (rationalPoints G) (Lie.AffinePoints M.specialFibre 𝓀[F]) :=
    { integral := ⟨M.integralPoints, hU⟩
      compact := hK
      red := reduce M
      first := ⟨M.congruenceSubgroup, hV⟩
      mem_first := by
        intro x
        constructor
        · intro hx
          exact ⟨M.congruenceSubgroup_le_integralPoints hx, (reduce_eq_one M _).mpr hx⟩
        · rintro ⟨hx, he⟩
          exact (reduce_eq_one M ⟨x, hx⟩).mp he
      coordinates := coordinates M h }
  exact ⟨g, rfl, rfl, fun x _ => reduce_sections M x⟩

end Langlands.Endoscopy.Weighted.RationalLie.ModelReduction
