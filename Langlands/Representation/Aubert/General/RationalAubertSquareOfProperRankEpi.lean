import Langlands.Representation.Aubert.General.RationalAubertRankDualComparison
import Langlands.Representation.Aubert.General.RationalAubertProperRankEpi
import Langlands.Representation.Aubert.General.RationalCuspidalNormalization
import Langlands.Representation.Aubert.General.FiniteLengthComparison

/-! # The natural Aubert square from epimorphisms on the proper ranks -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
universe u v w₁ w₂

namespace Langlands.SmoothRep

variable {H : Type w₁} [Group H] [TopologicalSpace H]

/-- A pointwise epimorphism from the square of an exact, irreducibility-preserving
functor to the identity on a finite-length stratum is a natural isomorphism. -/
def squareIsoOfEpi (D : SmoothRep.{0,w₁,w₂} ℂ H ⥤ SmoothRep.{0,w₁,w₂} ℂ H)
    (hd : PreservesFiniteLength D) (hx : PreservesFiniteLengthShortExact D)
    (hi : ∀ X, X.IsIrreducible → (D.obj X).IsIrreducible)
    (S : ObjectProperty (SmoothRep.{0,w₁,w₂} ℂ H)) (hs : S ≤ finiteLengthProperty H)
    (f : S.ι ⋙ D ⋙ D ⟶ S.ι) (hf : ∀ X, Epi (f.app X)) : S.ι ⋙ D ⋙ D ≅ S.ι := by
  refine NatIso.ofComponents (fun X => isoOfLengthComparison (F := D ⋙ D) (D := 𝟭 _)
    (PreservesFiniteLengthShortExact.comp hd hx hx) preservesFiniteLengthShortExact_id
    (fun Y hY => (repLength_eq_one_iff.mpr (hi _ (hi Y hY))).trans
      (repLength_eq_one_iff.mpr hY).symm) X.obj (hs _ X.property) (hs _ X.property)
    (f.app X) ((epi_iff_surjective _).mp (hf X))) ?_
  exact fun g => f.naturality g

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology

/-- Normalize the square on a realized rank. At full rank both factors are
identified with the identity by the degree-zero comparison. -/
def rationalAubertRankSquareIsoOfProperRankEpi (h : RationalAubertProperRankEpiStatement.{u,v})
    [Fintype (SimpleRoot i ν)] (t : ℕ) (ht : t ≤ Fintype.card (SimpleRoot i ν)) :
    let j := (rationalFiniteRank.{u,v} hG i ν hi hν t).ι
    let D := rationalAubertFunctor.{u,v} hG i ν hi hν
    j ⋙ D ⋙ D ≅ j := by
  let j := (rationalFiniteRank.{u,v} hG i ν hi hν t).ι
  let D := rationalAubertFunctor.{u,v} hG i ν hi hν
  by_cases ht' : t < Fintype.card (SimpleRoot i ν)
  · let f := h k G hG T i ν hi hν t ht'
    have he := rationalAubertExact.{u,v} k G hG T i ν hi hν
    exact squareIsoOfEpi D (rationalAubertFunctor_preservesFiniteLength hG i ν hi hν)
      he.2.2.2.2.1 he.2.2.2.2.2.1 _ (fun _ hX => hX.1) f.choose f.choose_spec
  · have e : Fintype.card (SimpleRoot i ν) = t := (le_antisymm ht (le_of_not_gt ht')).symm
    let a : j ⋙ D ≅ j := Functor.isoWhiskerRight (rationalCuspidalAubertIso hG i ν hi hν t e) j
    exact (Functor.associator j D D).symm ≪≫ Functor.isoWhiskerRight a D ≪≫ a

/-- Assemble the natural square by the support decomposition. -/
def rationalAubertSquareIsoOfProperRankEpi (h : RationalAubertProperRankEpiStatement.{u,v}) :
    let j := (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).ι
    let D := rationalAubertFunctor.{u,v} hG i ν hi hν
    j ⋙ D ⋙ D ≅ j := by
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i (relativeRootSystem k G hG T i hi) hi.isSplitSubtorus.1 ν
  let D := rationalAubertFunctor.{u,v} hG i ν hi hν
  exact glueFiniteLengthStrata (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (fun q => rationalFiniteRank.{u,v} hG i ν hi hν q.out.card)
    (fun q X hX hf => ⟨hf, rationalAubertSupport_rank hG i ν hi hν q.out X hX⟩)
    (D ⋙ D) (𝟭 _) (fun q => rationalAubertRankSquareIsoOfProperRankEpi hG i ν hi hν h
      q.out.card (Finset.card_le_univ q.out))

/-- The full natural square is equivalent to the existence of the proper-rank
maps, with componentwise epimorphy as the only size condition. -/
theorem rationalAubertFunctorInvolutivity_iff_properRankEpi :
    RationalAubertFunctorInvolutivityStatement.{u,v} ↔ RationalAubertProperRankEpiStatement.{u,v} := by
  constructor
  · intro h k _ _ _ _ G hG _ T i ν hi hν _ _ t _
    obtain ⟨a⟩ := h k G hG T i ν hi hν
    let r : rationalFiniteRank.{u,v} hG i ν hi hν t ≤
        finiteLengthProperty (RationalPoint k G.X) := fun _ hX => hX.1
    let b := Functor.isoWhiskerLeft (ObjectProperty.ιOfLE r) a
    exact ⟨b.hom, fun X => by change Epi (b.hom.app X); infer_instance⟩
  · intro h k _ _ _ _ G hG T i ν hi hν _
    let := hG.isAffineHom
    exact ⟨rationalAubertSquareIsoOfProperRankEpi hG i ν hi hν h⟩

/-- The same maps imply natural commutation with the smooth contragredient. -/
theorem rationalAubertContragredientNaturalCommutation_of_properRankEpi
    (h : RationalAubertProperRankEpiStatement.{u,v}) :
    RationalAubertContragredientNaturalCommutationStatement.{u,v} :=
  rationalAubertFunctorInvolutivity_iff_contragredientCommutation.mp
    (rationalAubertFunctorInvolutivity_iff_properRankEpi.mpr h)

end Langlands.Aubert.General.RationalPointFamily
