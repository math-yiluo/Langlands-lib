import Langlands.BruhatTits.RationalPoints.AdjointEntryBoundednessStatement
import Langlands.GroupScheme.Adjoint.AdjointRepresentationFinite
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Rational.SpectralFamilyBound
import Langlands.AlgebraicGeometry.PointTopology.AffineFiniteBoundedness
import Langlands.BruhatTits.RationalPoints.AdjointNormKernelBoundedPreimage

/-! # Boundedness from bounded adjoint matrix entries in the norm kernel: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.BruhatTits.RationalPoints

/-- A subgroup of the common kernel of the rational-character norms whose
adjoint matrices have bounded entries is algebraically bounded. -/
theorem adjointEntryBoundedness : AdjointEntryBoundednessStatement.{u} := by
  intro F _ _ _ _ G hG d c S hSN hSb
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence F G hG
  let : IsAffineHom A.X.hom := hq.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  let : IsAffineHom (GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
    GeneralLinear.isAffineHom_groupScheme _ _
  let : IsAffine (GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.left :=
    GeneralLinear.isAffine_groupScheme _ _
  let : IsFinite (hq.adjointDesc c).hom.hom.left := hq.isFinite_adjointDesc c
  have him := (Lie.adjointRepresentation c).isAlgebraicallyBounded_image_of_entries _
    (fun _ h => S.inv_mem h) hSb
  have hpre := isAlgebraicallyBounded_preimage_of_finite F (hq.adjointDesc c).hom.hom _ him
  have ha : IsAlgebraicallyBounded F A.X
      (rationalPoints.map q '' (S : Set (rationalPoints G))) := by
    apply hpre.mono
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g, hg, ?_⟩
    change g ≫ (Lie.adjointRepresentation c).hom.hom = (g ≫ q.hom.hom) ≫ (hq.adjointDesc c).hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hq.comp_adjointDesc c]
  apply (isAlgebraicallyBounded_adjoint_preimage_inter_normKernel G hG A q hq _ ha).mono
  exact fun g hg => ⟨⟨g, hg, rfl⟩, hSN hg⟩

end Langlands.BruhatTits.RationalPoints
