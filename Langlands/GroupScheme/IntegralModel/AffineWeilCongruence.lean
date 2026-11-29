import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.IntegralModel.CongruenceTower
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Congruence kernels of restrictions of integral models

For a finite projective `A`-algebra `O` and a group scheme `G` over `O`, a section of the
restriction `R_{O/A} G` reduces to the identity modulo an ideal `I` of `A` exactly when the
corresponding section of `G` reduces to the identity modulo `I O`. In particular the `n`-th
congruence kernel of the restriction of an integral model `M` over `O` consists of the sections
of `M` that are trivial modulo `𝔪_A^n O`.
-/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme

namespace AffineWeil

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Two algebra maps out of the base ring agree. -/
private theorem algHom_base_eq {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (f g : R →ₐ[R] S) : f = g :=
  Subsingleton.elim f g

/-- Triviality of a point after coefficient change is unchanged by a further isomorphism of
coefficients. -/
private theorem affinePointMap_eq_one_iff_of_comp {G : GroupScheme (Spec (CommRingCat.of B))}
    {S T T' : CommAlgCat.{u} (CommRingCat.of B)} (g : S ⟶ T) (e : T ≅ T') (h : S ⟶ T')
    (hge : g ≫ e.hom = h) (q : G.affinePoints S) :
    G.affinePointMap g q = 1 ↔ G.affinePointMap h q = 1 := by
  subst hge
  rw [affinePointMap_comp, MonoidHom.comp_apply]
  constructor
  · intro h
    rw [h, map_one]
  · intro h
    have h' := congrArg (G.affinePointMap e.inv) h
    rw [map_one, ← MonoidHom.comp_apply (G.affinePointMap e.inv) (G.affinePointMap e.hom),
      ← affinePointMap_comp, e.hom_inv_id, affinePointMap_id, MonoidHom.id_apply] at h'
    exact h'

variable [Module.Finite A B] [Module.Projective A B]
  (G : GroupScheme (Spec (CommRingCat.of B))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- **Reduction of sections of a restriction.** A section `x` of `R_{B/A} G` becomes trivial
over `A / I` exactly when the corresponding section of `G` becomes trivial over `B / I B`. -/
theorem affinePointMap_ofId_sectionsCoeffEquiv_eq_one_iff (I : Ideal A)
    (x : rationalPoints (groupScheme A B G)) :
    (groupScheme A B G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId A (A ⧸ I)))
        (sectionsCoeffEquiv A (groupScheme A B G) x) = 1 ↔
      G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId B (B ⧸ I.map (algebraMap A B))))
        (sectionsCoeffEquiv B G (sectionsEquiv A B G x)) = 1 := by
  have hbase : sectionsCoeffEquiv B G (sectionsEquiv A B G x) =
      tensorUnitPointsEquiv A B G
        (pointsEquiv A B G A (sectionsCoeffEquiv A (groupScheme A B G) x)) := by
    simp only [sectionsEquiv, basePointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have hq : pointsEquiv A B G A (sectionsCoeffEquiv A (groupScheme A B G) x) =
      G.affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.rid A B B).symm.toAlgHom)
        (sectionsCoeffEquiv B G (sectionsEquiv A B G x)) := by
    have hid : CommAlgCat.ofHom (Algebra.TensorProduct.rid A B B).toAlgHom ≫
        CommAlgCat.ofHom (Algebra.TensorProduct.rid A B B).symm.toAlgHom = 𝟙 _ := by
      apply CommAlgCat.hom_ext
      ext
    rw [hbase, tensorUnitPointsEquiv_apply,
      ← MonoidHom.comp_apply (G.affinePointMap _) (G.affinePointMap _), ← affinePointMap_comp,
      hid, affinePointMap_id, MonoidHom.id_apply]
  have step : (groupScheme A B G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId A (A ⧸ I)))
        (sectionsCoeffEquiv A (groupScheme A B G) x) = 1 ↔
      pointsEquiv A B G (A ⧸ I) ((groupScheme A B G).affinePointMap
        (CommAlgCat.ofHom (Algebra.ofId A (A ⧸ I)))
        (sectionsCoeffEquiv A (groupScheme A B G) x)) = 1 :=
    (MulEquiv.map_eq_one_iff _).symm
  rw [step, pointsEquiv_naturality, hq,
    ← MonoidHom.comp_apply (G.affinePointMap _) (G.affinePointMap _), ← affinePointMap_comp]
  refine affinePointMap_eq_one_iff_of_comp B _
    (CommAlgCat.isoMk (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm) _ ?_ _
  exact CommAlgCat.hom_ext (algHom_base_eq _ _)

end AffineWeil

namespace IntegralModel.AffineWeilGeneric

variable (A F O K : Type u)
  [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Algebra A O] [Algebra A K] [Algebra F K]
  [IsScalarTower A O K] [IsScalarTower A F K]
  [Module.Finite A O] [Module.Projective A O] [IsLocalRing A]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (M : IntegralModel O K G) [Smooth M.group.X.hom]

local instance : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

/-- **Congruence kernels of a restricted model.** An integral section of the restriction
`R_{O/A} M` lies in the `n`-th congruence kernel exactly when the corresponding integral section
of `M` becomes trivial over `O / 𝔪_A^n O`. -/
theorem mem_congruenceKernelAt_iff (n : ℕ+) (x : (model A F O K M).integralSections) :
    x ∈ (model A F O K M).congruenceKernelAt n ↔
      M.group.affinePointMap
          (CommAlgCat.ofHom (Algebra.ofId O
            (O ⧸ ((IsLocalRing.maximalIdeal A) ^ (n : ℕ)).map (algebraMap A O))))
          (AffineWeil.sectionsCoeffEquiv O M.group (modelSectionsEquiv A F O K M x)) = 1 := by
  refine Iff.trans ?_ (AffineWeil.affinePointMap_ofId_sectionsCoeffEquiv_eq_one_iff A O M.group
    ((IsLocalRing.maximalIdeal A) ^ (n : ℕ)) x)
  have h := AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom A
    (AffineWeil.groupScheme A O M.group) (IntegralModel.congruenceRing A n) x
  have hred : (model A F O K M).reductionAt n x =
      baseChangeSectionHom (Spec.algebraMap A (IntegralModel.congruenceRing A n))
        (AffineWeil.groupScheme A O M.group) x := rfl
  rw [IntegralModel.mem_congruenceKernelAt, hred]
  refine (MulEquiv.map_eq_one_iff (AffineWeil.sectionsCoeffEquiv
    (IntegralModel.congruenceRing A n) ((GroupScheme.baseChange (Spec.algebraMap A
      (IntegralModel.congruenceRing A n))).obj (AffineWeil.groupScheme A O M.group)))).symm.trans ?_
  rw [h, MulEquiv.map_eq_one_iff]

end IntegralModel.AffineWeilGeneric

end Langlands.GroupScheme
