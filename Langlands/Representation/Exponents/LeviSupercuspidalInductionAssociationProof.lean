import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof
import Langlands.Representation.Exponents.LeviSupercuspidalSameLeviFactorsProof
import Langlands.Representation.Exponents.RepresentedSameLeviNormalizerProof
import Langlands.Representation.Exponents.LeviJacquetInductionSupercuspidalFiltrationProof
import Langlands.Representation.Exponents.LeviCuspidalEmbeddingProof
import Langlands.Representation.Geometric.RepresentedGeometricLemmaProof

/-! # Finite length and association for represented supercuspidal induction -/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- The finite-length and association assertions of Renard VI.5.4. -/
theorem leviSupercuspidalInductionAssociation :
    LeviSupercuspidalInductionAssociationStatement.{u, v} := by
  have hgeo : RepresentedGeometricLemmaStatement.{u, v} := representedGeometricLemma
  have hind : LeviInductionNoSupercuspidalSubquotientStatement.{u, v} :=
    leviInductionNoSupercuspidalSubquotient
  have hemb : LeviCuspidalEmbeddingStatement.{u, max u v} := leviCuspidalEmbedding
  have hfilt : LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v} :=
    leviJacquetInductionSupercuspidalFiltration
  have hhom := leviSupercuspidalAssociationHom_of_filtration hfilt
  have hfac := leviSupercuspidalAssociationFactors_of_sameLevi
    (leviSupercuspidalSameLeviFactors_of_inputs hfilt
      (leviJacquetInductionNoSupercuspidal_of_geometricLemma hgeo hind) hhom
      (leviSupercuspidalInductionFiniteLength_of_geometricLemma hgeo hind hemb))
  exact leviSupercuspidalInductionAssociation_of_inputs hgeo hind hemb hhom hfac

end Langlands.Aubert.General.RepresentedParabolic
