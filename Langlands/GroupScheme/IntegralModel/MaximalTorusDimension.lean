import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelBaseChange
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Rational.SubgroupProductGeometry
import Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.Geometry

/-! # Dimensions of maximal tori in the fibres of a reductive integral model -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

section Field

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}

/-- The split rank over an algebraic closure. -/
def geometricSplitRank (G : GroupScheme (Spec (CommRingCat.of k))) : ℕ∞ :=
  splitRank ((baseChange (toAlgebraicClosure k)).obj G)

theorem IsMaximalTorus.geometricSplitRank_eq [IsAffineHom T.toGrp.X.hom]
    (hi : IsMaximalTorus i) (hG : IsConnectedReductive G) :
    geometricSplitRank G = (Lie.dimension T.toGrp : ℕ∞) := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hi.1.smooth
  have := hi.1.connectedSpace
  have ht := (maximalTorusBaseChange k (AlgebraicClosure k) G T i hi.1 hi.2.1).mp hi
  have hs := toriAreSplit_of_isSepClosed (AlgebraicClosure k) _ ht.1
  have := hs.isAffineHom
  have he := splitRank_eq_torusDimension_of_split_maximalTorus _ hs ht
    hG.baseChange_toAlgebraicClosure
  exact he.trans (congrArg (Nat.cast : ℕ → ℕ∞)
    (SubgroupProductOrbit.lie_dimension_baseChange T.toGrp (toAlgebraicClosure k)))

theorem IsMaximalTorus.lieDimension_eq [IsAffineHom T.toGrp.X.hom]
    {U : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.toGrp.X.hom]
    {j : U.toGrp ⟶ G} (hi : IsMaximalTorus i) (hj : IsMaximalTorus j)
    (hG : IsConnectedReductive G) :
    Lie.dimension T.toGrp = Lie.dimension U.toGrp :=
  Nat.cast_injective (R := ℕ∞)
    ((hi.geometricSplitRank_eq hG).symm.trans (hj.geometricSplitRank_eq hG))

end Field

section Comparison

variable {S : Scheme.{u}} {M : GroupScheme S} {D : CommGroupScheme S}
  {j : D.toGrp ⟶ M} {I : Type u} [Finite I]

/-- Compare a maximal torus in a field model of a fibre with a split
fibrewise maximal torus after passing to a common field. -/
theorem IsFibrewiseMaximalTorus.lieDimension_eq_card
    (hj : IsFibrewiseMaximalTorus j) (eD : D.toGrp ≅ splitTorus S I) (hM : IsReductive M)
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
    {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i) (hG : IsConnectedReductive G)
    (b : Spec (CommRingCat.of K) ⟶ S)
    (e : (baseChange (Spec.algebraMap k K)).obj G ≅ (baseChange b).obj M) :
    Lie.dimension T.toGrp = Nat.card I := by
  have := hM.smooth
  have := hM.isAffineHom
  have := hG.smooth
  have := hG.isAffineHom
  have := hi.1.smooth
  have := hi.1.connectedSpace
  have h := hM.isConnectedReductive_baseChange b
  have := h.isAffineHom
  have hit := ((maximalTorusBaseChange k K G T i hi.1 hi.2.1).mp hi).comp_iso e
  have hjt := hj.fieldPoint b
  have := hit.2.1.isAffineHom
  have := hjt.2.1.isAffineHom
  have : IsAffineHom ((baseChange b).obj D.toGrp).X.hom := hjt.2.1.isAffineHom
  have := (isSplitTorus_splitTorus I :
    IsSplitTorus (splitTorus (Spec (CommRingCat.of K)) I)).isAffineHom
  let E := (baseChange b).mapIso eD ≪≫ splitTorus.baseChangeIso b I
  exact (SubgroupProductOrbit.lie_dimension_baseChange T.toGrp (Spec.algebraMap k K)).symm.trans
    ((hit.lieDimension_eq hjt h).trans
      ((Lie.targetEquiv E K).finrank_eq.trans (splitTorus.finrank_lieKernel I K)))

end Comparison

namespace IntegralModel
open Langlands.LocalGalois.Separable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F G)

attribute [local instance] unramifiedModelClassificationAlgebra
  unramifiedModelClassificationScalarTower

private local instance : IsLocalHom (algebraMap ↥𝒪[F] (fixedFieldIntegers F)) :=
  haveI : IsLocalHom (algebraMap F (inertiaFixedField F)) :=
    isLocalHom_of_exists_map_ne_one ⟨0, by simp⟩
  Valuation.HasExtension.instIsLocalHomValuationInteger
    (vR := ValuativeRel.valuation F) (vS := fixedFieldValuation F)

/-- A generic and a special maximal torus of a reductive model have the
same Lie dimension. Neither torus needs to extend over the model. -/
theorem maximalTorus_lieDimension_eq (hM : IsReductive M.group)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {U : CommGroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField ↥𝒪[F])))}
    [IsAffineHom U.toGrp.X.hom]
    {i : T.toGrp ⟶ G} {j : U.toGrp ⟶ M.specialFibre}
    (hi : IsMaximalTorus i) (hj : IsMaximalTorus j) :
    Lie.dimension T.toGrp = Lie.dimension U.toGrp := by
  let A := fixedFieldIntegers F
  let L := inertiaFixedField F
  let : HenselianLocalRing A := fixedFieldIntegersIsHenselian F
  let : IsAlgClosed (IsLocalRing.ResidueField A) := (fixedFieldResidueIsAlgClosure F).1
  let N := M.baseChange A L
  have hN : IsReductive N.group := hM.baseChange (Spec.algebraMap ↥𝒪[F] A)
  obtain ⟨D, d, ⟨I, hI, ⟨eD⟩⟩, _, hd⟩ := strictHenselianSplitMaximalTorus A N.group hN
  have hd' : IsFibrewiseMaximalTorus d := hd
  have hG : IsConnectedReductive G :=
    (hM.isConnectedReductive_baseChange (Spec.algebraMap ↥𝒪[F] F)).of_iso M.genericIso.symm
  have hG₀ : IsConnectedReductive M.specialFibre :=
    hM.isConnectedReductive_baseChange (residueBaseMap ↥𝒪[F])
  exact (hd'.lieDimension_eq_card eD hN hi hG (Spec.algebraMap A L) N.genericIso.symm).trans
    (hd'.lieDimension_eq_card eD hN hj hG₀ (residueBaseMap A)
      (M.specialFibreBaseChangeIso A L)).symm

end IntegralModel
end Langlands.GroupScheme
