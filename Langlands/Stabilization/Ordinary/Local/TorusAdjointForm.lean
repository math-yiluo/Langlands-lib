import Langlands.Stabilization.Ordinary.Local.AdjointCocycleForm
import Langlands.Stabilization.Ordinary.Local.TorusTwistCopies

/-! # An adjoint twist with prescribed torus classes at full places -/

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField
open Langlands.GroupScheme Langlands.GroupScheme.NumberFieldHasseKernel
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois Langlands.Endoscopy
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- A local component of an adjoint cocycle is the pushforward of a representative
of the prescribed torus class, with the standard choice of decomposition map. -/
def IsTorusComponent (F : Type) [Field F] [NumberField F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {A : GroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ A) (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints A))
    (v : HeightOneSpectrum (𝓞 F)) (x : LocalTorusH1 F (v.adicCompletion F) T) : Prop :=
  let L := v.adicCompletion F
  ∃ (y : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L T))
    (hy : IsLocallyConstant y.val),
    lcClass y hy = x ∧
    ∀ σ, Lie.affineMap A ((PlaceEmbeddings.standard F).finite v)
      (a.val (finiteDecomposition F v σ)) =
        affinePointsTarget T.toGrp i (CommAlgCat.of F (AlgebraicClosure L)) (y.val σ)

/-- With a map from a torus to the adjoint group, a multiple of the order of a local
torus class suffices to realize all its copies by an actual inner form. -/
def TorusAdjointFormStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) (i : T.toGrp ⟶ A),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp →
    ∀ (P : FullCompletion F E) (x : LocalTorusH1 F (P.v.adicCompletion F) T)
      (S : Finset (HeightOneSpectrum (𝓞 F))), P.v ∈ S →
      (∀ v ∈ S, ∃ Q : FullCompletion F E, Q.v = v) → orderOf x ∣ S.card →
      ∃ (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints A))
        (H : GroupScheme (Spec (CommRingCat.of F)))
        (e : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) G),
        IsLocallyConstant a.val ∧ IsConnectedReductive H ∧
        IsAdjointTwist F (AlgebraicClosure F) hq a H e ∧
        IsTorusComponent F i a P.v x ∧
        (∀ v ∈ S, ∃ y, SameTorusValues F T hT P.v v x y ∧ IsTorusComponent F i a v y) ∧
        (∀ v ∉ S, IsLocallyTrivialAt A (v.adicCompletion F)
          ((PlaceEmbeddings.standard F).finite v) a) ∧
        ∀ w : NumberField.InfinitePlace F, w.IsReal →
          IsLocallyTrivialAt A w.Completion ((PlaceEmbeddings.standard F).infinite w) a

end Langlands.Stabilization.Ordinary.Local
