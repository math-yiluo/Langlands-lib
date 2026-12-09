import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytificationMono
import Langlands.Cohomology.ArtinComparison.ComplexAnalytificationStalkFlatnessReduction
import Langlands.Cohomology.ArtinComparison.ComplexAffineSpaceStalkFlatness
import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGermsProof
import StacksFrontier.Topology.Sheaves.RingedSpace.FlatModulePullback

/-! # Monomorphisms and flat complex analytification -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

/-- Stalkwise flatness of the complex analytification map implies preservation of
monomorphisms by analytification of modules. -/
theorem complexModuleAnalytification_preservesMono_of_flat (X : Over (Spec (.of ℂ)))
    (hflat : IsFlat (complexAnalytificationMap X)) :
    (complexModuleAnalytification X).PreservesMonomorphisms := by
  exact RingedSpaceModuleAdjunction.preservesMonomorphisms_modulePullback_of_isFlat
    (complexAnalytificationMap X) hflat

private theorem exists_closedImmersion_complexAffineSpace (X : Over (Spec (.of ℂ)))
    [IsAffine X.left] [LocallyOfFiniteType X.hom] :
    ∃ (n : ℕ) (i : X ⟶ complexAffineSpace n), IsClosedImmersion i.left := by
  obtain ⟨φ, hφ⟩ := Spec.homEquiv.symm.surjective (X.left.isoSpec.inv ≫ X.hom)
  change Spec.map φ = X.left.isoSpec.inv ≫ X.hom at hφ
  have hSpec : LocallyOfFiniteType (Spec.map φ) := by
    rw [hφ]
    infer_instance
  let : Algebra ℂ Γ(X.left, ⊤) := φ.hom.toAlgebra
  have hft : Algebra.FiniteType ℂ Γ(X.left, ⊤) :=
    HasRingHomProperty.Spec_iff.mp hSpec
  obtain ⟨n, b, hb⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let bCat := CommRingCat.ofHom b.toRingHom
  have hbCat : IsClosedImmersion (Spec.map bCat) :=
    IsClosedImmersion.spec_of_surjective bCat hb
  have he : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) ≫ bCat = φ := by
    ext z
    exact b.commutes z
  let i : X ⟶ complexAffineSpace n := Over.homMk (X.left.isoSpec.hom ≫ Spec.map bCat) (by
    change (X.left.isoSpec.hom ≫ Spec.map bCat) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = X.hom
    rw [Category.assoc, ← Spec.map_comp, he, hφ, Iso.hom_inv_id_assoc])
  refine ⟨n, i, ?_⟩
  change IsClosedImmersion (X.left.isoSpec.hom ≫ Spec.map bCat)
  infer_instance

/-- The analytic Nullstellensatz and flatness on affine space imply preservation of
monomorphisms by complex analytification on every reduced locally finite-type scheme. -/
theorem complexModuleAnalytificationPreservesMono_of_affineSpace
    (hNS : ClosedImmersionVanishingGermsStatement)
    (hAffine : ∀ n, IsFlat (complexAnalytificationMap (complexAffineSpace n))) :
    ComplexModuleAnalytificationPreservesMonoStatement := by
  intro X _ _
  apply complexModuleAnalytification_preservesMono_of_flat
  intro x
  obtain ⟨U, q, hq⟩ := exists_affineOpenPoint ℂ X ℂ (show RingPoint ℂ X ℂ from x)
  let XU := openOver ℂ X U.val
  let j : XU ⟶ X := openOverι ℂ X U.val
  let xU : complexPoints XU := q
  have hxU : complexPointMap j xU = x := hq
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.val.ι)
  have : IsAffine XU.left := U.property
  have : IsReduced XU.left := isReduced_of_isOpenImmersion j.left
  have : LocallyOfFiniteType XU.hom :=
    inferInstanceAs (LocallyOfFiniteType (j.left ≫ X.hom))
  obtain ⟨n, i, hi⟩ := exists_closedImmersion_complexAffineSpace XU
  have hU := complexAnalytification_isFlat_of_closedImmersion hNS i (hAffine n)
  rw [← hxU]
  exact (complexAnalytification_isFlatAt_iff_of_openImmersion j xU).mpr (hU xU)

/-- The analytic Nullstellensatz gives preservation of monomorphisms by complex analytification. -/
theorem complexModuleAnalytificationPreservesMono_of_vanishingGerms
    (hNS : ClosedImmersionVanishingGermsStatement) :
    ComplexModuleAnalytificationPreservesMonoStatement :=
  complexModuleAnalytificationPreservesMono_of_affineSpace hNS
    (complexAnalytification_isFlat_complexAffineSpace hNS)

/-- Complex analytification of modules preserves monomorphisms on reduced complex schemes
locally of finite type. -/
theorem complexModuleAnalytificationPreservesMono :
    ComplexModuleAnalytificationPreservesMonoStatement :=
  complexModuleAnalytificationPreservesMono_of_vanishingGerms closedImmersionVanishingGerms

end Langlands.Cohomology.ArtinComparison
