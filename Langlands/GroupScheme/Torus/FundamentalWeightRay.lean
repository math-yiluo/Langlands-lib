import Langlands.GroupScheme.Torus.WeilBasisCoordinates
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit
import Langlands.GroupScheme.Reductive.InnerStarWeights

/-! # A positive ray in fundamental-weight coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option maxHeartbeats 800000 in
/-- For a simply connected group with a Galois-stable base the positive-coroot
sum descends to a regular cocharacter. In a Weil presentation realizing the
fundamental weights it has one positive exponent per field factor. -/
def FundamentalWeightRayStatement : Prop :=
  ∀ {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData k L G) [Fintype d.rootIndex] (h : IsSimplyConnected G),
    (∀ σ : L ≃ₐ[k] L, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) →
    let W := Langlands.RootDatum.fundamentalWeightBasis d.rootDatum d.base
      (d.corootSpan_eq_top_of_simplyConnected h)
    IntegralWeylVector.positiveRootSum d.rootDatum d.base = (2 : ℤ) • ∑ j, W j ∧
    ∃ (ν : cocharacterLattice d.torus) (n : ℕ) (E : ULift.{u} (Fin n) → IntermediateField k L)
      (e : (Σ i, E i →ₐ[k] L) ≃ d.base.support)
      (a : d.torus ≅ WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E i))
      (w : ULift.{u} (Fin n) → ℕ),
      cocharacterLattice.baseChange (algebraBaseMap k L) d.torus ν =
        BasedBorelExponent.positiveCorootSum d.rootDatum d.base ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ d.inclusion)).IsRepresentedBy d.inclusion ∧
      (∀ i, 0 < w i) ∧
      (∀ j : Σ i, E i →ₐ[k] L, d.rootDatum.toLinearMap (W (e j))
        (cocharacterLattice.baseChange (algebraBaseMap k L) d.torus ν) = (w j.1 : ℤ)) ∧
      (∀ (σ : L ≃ₐ[k] L) (j : Σ i, E i →ₐ[k] L),
        characterLattice.galoisRepresentation k L d.torus σ (W (e j)) =
          W (e ⟨j.1, σ.toAlgHom.comp j.2⟩)) ∧
      ∀ (Y : Over (Spec (CommRingCat.of L)))
        (x : Y ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj d.torus).X)
        (j : Σ i, E i →ₐ[k] L),
        Gm.pointsEquiv _ Y (x ≫ (CommGroupScheme.groupHom (W (e j))).hom.hom) =
          WeilGm.productEmbeddingPointsEquiv k L E Y
            (x ≫ (CommGroupScheme.groupHom
              ((CommGroupScheme.baseChange (algebraBaseMap k L)).map a.hom)).hom.hom) j

end Langlands.GroupScheme
