import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleRealizationReductionProof
import Langlands.Endoscopy.Weighted.ToralConjugation
import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Torus.MaximalDescent
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Rational maximal tori conjugate to a rational maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

namespace DiagramExistence

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "A" => CommAlgCat.of F K
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Homomorphisms commute with the Galois action on coefficient points. -/
theorem affinePointsTarget_galois {G Q : GroupScheme (Spec (CommRingCat.of F))} (q : G ⟶ Q)
    (σ : K ≃ₐ[F] K) (g : G.affinePoints A) :
    G.affinePointsTarget q A (σ • g) = σ • G.affinePointsTarget q A g := by
  change G.affinePointsTarget q _ (GaloisPoint.conjugate F K G σ g) =
    GaloisPoint.conjugate F K Q σ _
  simp only [affinePointsTarget_apply, GaloisPoint.conjugate, affinePointMap_apply,
    Category.assoc]

/-- Over an algebraically closed field, conjugation by a point which maps the
points of a closed torus into themselves maps the torus into itself. -/
private theorem range_conj_le [IsAlgClosed K] {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ G)
    [IsReduced ((𝔹).obj T.toGrp).X.left] [LocallyOfFiniteType ((𝔹).obj T.toGrp).X.hom]
    (ht : IsClosedSubgroup ((𝔹).map t))
    (y : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((𝔹).obj G).X)
    (hy : ∀ z : affinePoints T.toGrp A, ∃ z',
      affinePointsTarget T.toGrp t A z' =
        TransferFactor.basePoints F K G y * affinePointsTarget T.toGrp t A z *
          (TransferFactor.basePoints F K G y)⁻¹) :
    SubgroupFunctor.range ((𝔹).map t ≫ (((𝔹).obj G).innerIso y).hom) ≤
      SubgroupFunctor.range ((𝔹).map t) := by
  apply SubgroupFunctor.range_le_of_algClosed_points ht
  intro p hp
  obtain ⟨q, rfl⟩ := SubgroupFunctor.mem_range.mp hp
  obtain ⟨z', hz'⟩ := hy (TransferFactor.basePoints F K T.toGrp q)
  refine SubgroupFunctor.mem_range.mpr ⟨(TransferFactor.basePoints F K T.toGrp).symm z', ?_⟩
  apply (TransferFactor.basePoints F K G).injective
  rw [TransferFactor.basePoints_comp_baseChange, MulEquiv.apply_symm_apply, hz',
    Grp.comp_hom_hom, ← Category.assoc, TransferFactor.basePoints_comp_innerIso,
    TransferFactor.basePoints_comp_baseChange]

/-- Let `t : T → G` be a maximal torus of a smooth affine group over `F`, with
`K/F` Galois and `K` algebraically closed, and let `m ∈ G(K)`.  If for every
`σ` conjugation by `m σ(m)⁻¹` maps `t(T(K))` into itself, then the conjugate
torus `m⁻¹ t(T) m` is defined over `F`: there is a maximal torus `t' : T' → G`
over `F` and an isomorphism `c : T'_K ≅ T_K` with `t(c(y)) = m t'(y) m⁻¹`. -/
theorem exists_conjugate_torus [IsGalois F K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (m : G.affinePoints A)
    (hm : ∀ (σ : K ≃ₐ[F] K) (y : affinePoints T.toGrp A), ∃ y',
      affinePointsTarget T.toGrp t A y' =
        m * (σ • m)⁻¹ * affinePointsTarget T.toGrp t A y * (m * (σ • m)⁻¹)⁻¹) :
    ∃ (T' : CommGroupScheme (Spec (CommRingCat.of F))) (t' : T'.toGrp ⟶ G)
      (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T' ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
      IsMaximalTorus t' ∧ GeometricLie.ConjugatesTori K t' t m c := by
  have : Smooth T.toGrp.X.hom := ht.1.smooth
  have : Smooth ((𝔹).obj T.toGrp).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd T.toGrp.X.hom (algebraBaseMap F K)))
  have : IsReduced ((𝔹).obj T.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      ((𝔹).obj T.toGrp).X.hom
  have hmax0 : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((𝔹).map t) :=
    (maximalTorusBaseChange F K G T t ht.1 ht.2.1).mp ht
  have hcl : IsClosedSubgroup ((𝔹).map t) := hmax0.2.1
  -- The twisting relation `σ(m⁻¹) = m⁻¹ (m σ(m)⁻¹)`.
  have hx (σ : K ≃ₐ[F] K) :
      GaloisPointComparison.rationalConjugate F K G σ
          ((TransferFactor.basePoints F K G).symm m⁻¹) =
        (TransferFactor.basePoints F K G).symm m⁻¹ *
          (TransferFactor.basePoints F K G).symm (m * (σ • m)⁻¹) := by
    apply (TransferFactor.basePoints F K G).injective
    rw [TransferFactor.basePoints_eq_baseChangeCoeffEquiv',
      GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate,
      ← TransferFactor.basePoints_eq_baseChangeCoeffEquiv', map_mul,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    change σ • m⁻¹ = _
    rw [smul_inv', inv_mul_cancel_left]
  -- Conjugation by `m σ(m)⁻¹` preserves the torus.
  have hy (σ : K ≃ₐ[F] K) :
      SubgroupFunctor.range ((𝔹).map t ≫ (((𝔹).obj G).innerIso
          ((TransferFactor.basePoints F K G).symm (m * (σ • m)⁻¹))).hom) =
        SubgroupFunctor.range ((𝔹).map t) := by
    apply le_antisymm
    · apply range_conj_le t hcl
      intro z
      rw [MulEquiv.apply_symm_apply]
      exact hm σ z
    · -- The reverse inclusion, from the relation for `σ⁻¹` transported by `σ`.
      have hrev : SubgroupFunctor.range ((𝔹).map t ≫ (((𝔹).obj G).innerIso
          ((TransferFactor.basePoints F K G).symm (m * (σ • m)⁻¹))⁻¹).hom) ≤
            SubgroupFunctor.range ((𝔹).map t) := by
        apply range_conj_le t hcl
        intro z
        rw [map_inv, MulEquiv.apply_symm_apply, inv_inv]
        obtain ⟨z', hz'⟩ := hm σ⁻¹ (σ⁻¹ • z)
        refine ⟨σ • z', ?_⟩
        have h1 := congrArg (fun p => σ • p) hz'
        simp only [smul_mul', smul_inv', smul_inv_smul] at h1
        rw [affinePointsTarget_galois, h1, ← affinePointsTarget_galois, smul_inv_smul]
        group
      intro V p hp
      have hp' : p ≫ (((𝔹).obj G).innerIso
          ((TransferFactor.basePoints F K G).symm (m * (σ • m)⁻¹))⁻¹).hom.hom.hom ∈
            (SubgroupFunctor.range ((𝔹).map t)).carrier V := by
        apply hrev
        obtain ⟨q, rfl⟩ := SubgroupFunctor.mem_range.mp hp
        exact SubgroupFunctor.mem_range.mpr ⟨q, by rw [Grp.comp_hom_hom, Category.assoc]⟩
      obtain ⟨q, hq⟩ := SubgroupFunctor.mem_range.mp hp'
      refine SubgroupFunctor.mem_range.mpr ⟨q, ?_⟩
      rw [Grp.comp_hom_hom, ← Category.assoc, hq, Category.assoc, ← Grp.comp_hom_hom,
        ← innerIso_mul_hom, mul_inv_cancel, innerIso_one_hom,
        Grp.id_hom_hom, Category.comp_id]
  have hinv (σ : K ≃ₐ[F] K) := LocalDuality.NormalizerCocycleRealizationReductionProof.range_radicalGaloisHom_comp_innerIso_eq
    t ((TransferFactor.basePoints F K G).symm m⁻¹) σ _ (hx σ) (hy σ)
  have hmax : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((𝔹).map t ≫ (((𝔹).obj G).innerIso ((TransferFactor.basePoints F K G).symm m⁻¹)).hom) :=
    hmax0.comp_iso _
  obtain ⟨T₀, j, e, hj, -, hje⟩ := hmax.exists_descent_of_overlap_range_eq
    (Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hmax.2.1 hinv)
  refine ⟨T₀, j, LocalDuality.NormalizerCocycleRealizationReductionProof.commIsoOfGrpIso e,
    hj, ?_⟩
  unfold GeometricLie.ConjugatesTori
  dsimp only
  rw [hje, Category.assoc, Category.assoc, ← innerIso_mul_hom,
    ← DiagramGeometricClassProof.basePoints_symm_eq_sectionOver, map_inv, mul_inv_cancel,
    innerIso_one_hom, Category.comp_id]
  rfl

end DiagramExistence

end Langlands.Endoscopy.Weighted
