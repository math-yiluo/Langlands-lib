import Langlands.Endoscopy.Weighted.DiagramRationalPinning
import Langlands.GroupScheme.Reductive.GaloisPinningIso
import Langlands.GroupScheme.Descent.Data
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.GaloisPointRational

/-! # Descent of the pinned comparison of centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- All Galois conjugates of the comparison differ from it by inner
automorphisms of the source over the algebraic closure. -/
def DiagramInnerComparison {F K : Type u} [Field F] [Field K] [Algebra F K]
    {D E : GroupScheme (Spec (CommRingCat.of F))}
    (ψ : (GroupScheme.baseChange (algebraBaseMap F K)).obj D ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj E) : Prop :=
  ∀ σ : K ≃ₐ[F] K, ∃ z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj D),
    Descent.pullIso (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      (galoisBaseMap_over F K σ) ψ =
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj D).innerIso z ≪≫ ψ

/-- In the inner class of the comparison find a rational isomorphism which
respects the pinnings after scalar extension. The correction preserves each
dominant cocharacter already transported to a dominant cocharacter. -/
def DiagramPinnedDescentStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {D E : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom D.X.hom] [IsAffineHom E.X.hom]
    [LocallyOfFiniteType D.X.hom] [LocallyOfFiniteType E.X.hom]
    (p : GaloisPinningData F K D) (q : GaloisPinningData F K E)
    (ψ : (GroupScheme.baseChange (algebraBaseMap F K)).obj D ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj E),
    DiagramRationalVectors p → DiagramRationalVectors q → DiagramInnerComparison ψ →
    ∃ (s : p.Iso q) (r : p.toSplitPinning.Iso q.toSplitPinning)
      (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj D)),
      r.groupIso = s.baseChangeGroupIso ∧ r.torusIso = s.baseChangeTorusIso ∧
      r.groupIso = ((GroupScheme.baseChange (algebraBaseMap F K)).obj D).innerIso x ≪≫ ψ ∧
      ∀ (ν : cocharacterLattice p.toSplitPinning.torus)
        (ν' : cocharacterLattice q.toSplitPinning.torus),
        (∀ i ∈ p.base.support, 0 ≤ p.rootDatum.root' i ν) →
        (∀ i ∈ q.base.support, 0 ≤ q.rootDatum.root' i ν') →
        let χ := CommGroupScheme.groupHom ν ≫ p.toSplitPinning.inclusion
        χ ≫ ψ.hom = CommGroupScheme.groupHom ν' ≫ q.toSplitPinning.inclusion →
        χ ≫ (((GroupScheme.baseChange (algebraBaseMap F K)).obj D).innerIso x).hom = χ ∧
          ν ≫ s.baseChangeTorusIso.hom = ν'


end Langlands.Endoscopy.Weighted
