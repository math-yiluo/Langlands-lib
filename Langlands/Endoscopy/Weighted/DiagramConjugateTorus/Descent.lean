import Langlands.Endoscopy.Weighted.DiagramConjugateTorus.GaloisDensity
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleRealizationReductionProof
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.GroupScheme.Absolute.SmoothSubgroupPointComparison
import Langlands.GroupScheme.Rational.TorusTransporterOrbit
import Langlands.GroupScheme.Torus.Geometry

/-! # Galois descent of the conjugate torus

Let `t : T → G` be a maximal torus over a nonarchimedean local field `F` of characteristic
zero and `g` an unramified integral point of `G` over `F^sep`. If conjugation by
`g (σ g)⁻¹` preserves the points of `T` for the Frobenius lift `σ`, then the conjugate of the
base change of `t` by `g⁻¹` is Galois invariant and descends to a maximal torus `s : S → G`
over `F` (`exists_conjugate_torus`). -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramConjugateTorus

open GroupScheme LocalGalois.Separable GaloisPointComparison
open Langlands.Endoscopy.LocalDuality.NormalizerCocycleRealizationReductionProof

set_option backward.isDefEq.respectTransparency false

universe u

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The section over `K` given by the coefficient comparison is `sectionOver`. -/
theorem coeffEquiv_symm_eq_sectionOver (G : GroupScheme (Spec (CommRingCat.of F)))
    (g : G.affinePoints (CommAlgCat.of F K)) :
    (baseChangeCoeffEquiv F K G).symm g = GeometricLie.sectionOver K g := by
  apply (baseChangeCoeffEquiv F K G).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, GeometricLie.sectionOver,
    AffineWeil.sectionsCoeffEquiv_symm_left]
  exact (congrArg (fun p => p.left)
    ((Lie.affineBaseChangeEquiv F K G K).apply_symm_apply g)).symm.trans
    (Lie.affineBaseChangeEquiv_left F K G K _)

/-- A `K`-point of the base change lies in the image of a base-changed homomorphism exactly
when the corresponding coefficient point does. -/
theorem mem_range_baseChange_iff {T G : GroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ G)
    (z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    z ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map f)).carrier
        (Over.mk (𝟙 _)) ↔
      baseChangeCoeffEquiv F K G z ∈ (T.affinePointsTarget f (CommAlgCat.of F K)).range := by
  rw [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨baseChangeCoeffEquiv F K T w, (baseChangeCoeffEquiv_map F K f w).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨(baseChangeCoeffEquiv F K T).symm a, ?_⟩
    apply (baseChangeCoeffEquiv F K G).injective
    change baseChangeCoeffEquiv F K G (rationalPoints.map _ _) = _
    rw [baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply, ha]

/-- If the coefficient point of `n` normalizes the points of the image of `t`, then
conjugation by `n` preserves the image of the base change of `t`. -/
theorem range_comp_innerIso_eq_of_normalizes [IsAlgClosed K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {G : GroupScheme (Spec (CommRingCat.of F))}
    (t : T.toGrp ⟶ G) (ht : IsTorus T.toGrp)
    (hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map t))
    (n : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hn : (affinePointsTarget T.toGrp t (CommAlgCat.of F K)).range.map
        (MulAut.conj (baseChangeCoeffEquiv F K G n)).toMonoidHom =
      (affinePointsTarget T.toGrp t (CommAlgCat.of F K)).range) :
    SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map t ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso n).hom) =
      SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map t) := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  have : Smooth T.toGrp.X.hom := ht.smooth
  have : Smooth (B.obj T.toGrp).X.hom := by
    change Smooth (Limits.pullback.snd _ _)
    infer_instance
  have hcl : IsClosedSubgroup (B.map t) := hmaxK.2.1
  have hcl' : IsClosedSubgroup (B.map t ≫ ((B.obj G).innerIso n).hom) :=
    (hmaxK.comp_iso ((B.obj G).innerIso n)).2.1
  have : IsClosedImmersion (B.map t).hom.hom.left := hcl
  have : IsClosedImmersion (B.map t ≫ ((B.obj G).innerIso n).hom).hom.hom.left := hcl'
  have hrep : (SubgroupFunctor.range (B.map t)).IsRepresentedBy (B.map t) :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  have hrep' : (SubgroupFunctor.range (B.map t ≫ ((B.obj G).innerIso n).hom)).IsRepresentedBy
      (B.map t ≫ ((B.obj G).innerIso n).hom) :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  rw [SubgroupFunctor.IsRepresentedBy.eq_iff_algClosed_points_of_smooth hrep' hrep hcl' hcl]
  ext z
  rw [← SubgroupFunctor.basePoint_smul_range, SubgroupFunctor.mem_basePoint_smul,
    constantPoint_self, mem_range_baseChange_iff, mem_range_baseChange_iff, map_mul, map_mul,
    map_inv]
  have hN := Subgroup.inv_mem _ ((map_conj_eq_iff _ _).1 hn)
  rw [Subgroup.mem_normalizer_iff] at hN
  rw [hN (baseChangeCoeffEquiv F K G z), inv_inv]

end Points

section Descent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

set_option maxHeartbeats 1000000 in
/-- The conjugate `g⁻¹ T g` over `F^sep` descends to a maximal torus of `G` over `F`. -/
theorem exists_conjugate_torus {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] (M : IntegralModel ↥𝒪[F] F G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (g : G.affinePoints (CommAlgCat.of F (SeparableClosure F))) (hg : g ∈ unramifiedUnit M)
    (hσ : (affinePointsTarget T.toGrp t (CommAlgCat.of F (SeparableClosure F))).range.map
        (MulAut.conj (g * (diagramFrobenius F • g)⁻¹)).toMonoidHom =
      (affinePointsTarget T.toGrp t (CommAlgCat.of F (SeparableClosure F))).range) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ G)
      (c : (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj S ≅
        (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj T),
      IsMaximalTorus s ∧ GeometricLie.ConjugatesTori (SeparableClosure F) s t g c := by
  let K := SeparableClosure F
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let x : rationalPoints (B.obj G) := (baseChangeCoeffEquiv F K G).symm g
  have hxg : x = GeometricLie.sectionOver K g := coeffEquiv_symm_eq_sectionOver G g
  have hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      (B.map t) :=
    (maximalTorusBaseChange F K G T t ht.1 ht.2.1).mp ht
  have hmax : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      (B.map t ≫ ((B.obj G).innerIso x⁻¹).hom) :=
    hmaxK.comp_iso _
  have hinv : ∀ τ : K ≃ₐ[F] K, SubgroupFunctor.range
      (radicalGaloisHom (B.map t ≫ ((B.obj G).innerIso x⁻¹).hom) τ) =
      SubgroupFunctor.range (B.map t ≫ ((B.obj G).innerIso x⁻¹).hom) := by
    intro τ
    refine range_radicalGaloisHom_comp_innerIso_eq t x⁻¹ τ
      (x * rationalConjugate F K G τ x⁻¹) (by rw [inv_mul_cancel_left]) ?_
    refine range_comp_innerIso_eq_of_normalizes t ht.1 hmaxK _ ?_
    have h := map_conj_eq_of_frobenius M t g hg hσ τ
    have hφ : baseChangeCoeffEquiv F K G (x * rationalConjugate F K G τ x⁻¹) =
        g * (τ • g)⁻¹ := by
      rw [map_mul, baseChangeCoeffEquiv_rationalConjugate, map_inv, map_inv,
        MulEquiv.apply_symm_apply]
      rfl
    rw [hφ]
    exact h
  obtain ⟨S, s, e, hs, -, hse⟩ := hmax.exists_descent_of_overlap_range_eq
    (Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hmax.2.1 hinv)
  refine ⟨S, s, commIsoOfGrpIso e, hs, ?_⟩
  change e.hom ≫ B.map t = B.map s ≫ ((B.obj G).innerIso (GeometricLie.sectionOver K g)).hom
  rw [hse, ← hxg, Category.assoc, Category.assoc, innerIso_inv_hom, Iso.inv_hom_id,
    Category.comp_id]

end Descent

end Langlands.Endoscopy.Weighted.DiagramConjugateTorus
