import Langlands.GroupScheme.Rational.QuinticNormOneCentralizer
import Langlands.GroupScheme.Rational.TypeE8QuinticProperSubgroup
import Langlands.GroupScheme.Rational.QuasiSplitTypeE8Splitting
import Langlands.GroupScheme.Reductive.TitsIndexCartanIsoComparison
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof

/-! # The anisotropic quintic twist from finite norm-one maps -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

/-- A finite map from the quintic norm-one torus in the small absolutely
almost simple subgroup that becomes isotropic over the quintic extension. -/
def QuinticNormOneMapOfLieDimensionAtMostTwentyFive
    (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] : Prop :=
  let N := WeilGm.normOneCommGroupScheme (CommRingCat.of F) L
  ∀ (D : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom D.X.hom]
    [LocallyOfFiniteType D.X.hom], IsAbsolutelyAlmostSimple D → IsAnisotropic D →
      Lie.dimension D ≤ 25 →
      ¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap F L)).obj D) →
        ∃ n : N.toGrp ⟶ D, IsFinite n.hom.hom.left

/-- A finite map from the quintic norm-one torus in the nontrivial derived
centralizer, whose split rank over the quintic extension is at most four. -/
def QuinticNormOneMapOfRankAtMostFour
    (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] : Prop :=
  let N := WeilGm.normOneCommGroupScheme (CommRingCat.of F) L
  let B := GroupScheme.baseChange (algebraBaseMap F L)
  ∀ (D : GroupScheme (Spec (CommRingCat.of F))), IsSimplyConnected D → IsAnisotropic D →
    HasSplitMaximalTorus (B.obj D) → splitRank (B.obj D) ≤ 4 → HasNontrivialPoints D →
      ∃ n : N.toGrp ⟶ D, IsFinite n.hom.hom.left

section Pinned

variable (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

local notation "S" => Spec (CommRingCat.of F)
local notation "b" => algebraBaseMap F L
local notation "B" => GroupScheme.baseChange b
local notation "C" => CommGroupScheme.baseChange b

/-- Given the two finite norm-one map results, the proper-subgroup theorem
and the successive centralizers produce an anisotropic quintic-split maximal
 torus in the original group. -/
theorem typeE8QuinticMaximalTorus_of_normOneMaps [CharZero F]
    (hL : Module.finrank F L = 5)
    (hsq : ∀ a : F, ∃ c : F, c ^ 2 = a) (hcu : ∀ a : F, ∃ c : F, c ^ 3 = a)
    (H : GroupScheme S) [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (hH : IsSimplyConnected H) (han : IsAnisotropic H)
    (p : SplitPinning ((B).obj H)) (e : p.base.support ≃ Fin 8)
    (hE : ∀ a c, p.rootDatum.pairing a.val c.val = CartanMatrix.E 8 (e a) (e c))
    (hFirst : QuinticNormOneMapOfLieDimensionAtMostTwentyFive F L)
    (hSecond : QuinticNormOneMapOfRankAtMostFour F L) :
    ∃ (T : CommGroupScheme S) (t : T.toGrp ⟶ H),
      IsMaximalTorus t ∧ IsAnisotropic T.toGrp ∧ IsSplitTorus ((C).obj T).toGrp := by
  have hHL : IsSimplyConnected ((B).obj H) := isSimplyConnectedFieldExtension F L H hH
  obtain ⟨D, j, hDa, hj, hD, _, hDiso, hDdim, hDabs⟩ :=
    typeE8QuinticAbsolutelyAlmostSimpleSubgroup F L hL hsq hcu H hH.isSemisimple han hHL p e hE
  let : IsAffineHom D.X.hom := hDa
  let : Smooth D.X.hom := hD.isConnectedReductive.smooth
  have hDan := han.of_isClosedSubgroup hj
  obtain ⟨n, hn⟩ := hFirst D hDabs hDan hDdim hDiso
  let : IsClosedImmersion j.hom.hom.left := hj
  let : IsFinite n.hom.hom.left := hn
  have hnj : IsFinite (n ≫ j).hom.hom.left := by
    change IsFinite (n.hom.hom.left ≫ j.hom.hom.left)
    infer_instance
  have hRank : splitRank ((B).obj H) = 8 := by
    rw [p.splitRank_eq_card_base_of_isSimplyConnected hHL, Nat.card_congr e, Nat.card_fin]
    rfl
  exact exists_quinticSplitMaximalTorus_of_finite_normOne F L hL hH han
    ⟨p.torus, p.inclusion, p.isSplitTorus, p.isMaximalTorus⟩ hRank (n ≫ j) hnj hSecond

end Pinned

section CartanTransport

variable {F L : Type u} [Field F] [Field L] [Algebra F L] [Algebra.IsSeparable F L]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]

local notation "B" => GroupScheme.baseChange (algebraBaseMap F L)

/-- The split pinning after a separable extension retains the numbered Cartan
matrix of the original Tits index through an actual isomorphism over the extension. -/
private theorem exists_typeE8_numbering_of_split_baseChangeIso
    (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8)
    (hE : ∀ a c, d.cartan a c = CartanMatrix.E 8 (e a) (e c))
    (p : SplitPinning ((B).obj H)) (z : (B).obj H ≅ (B).obj G) :
    ∃ r : p.base.support ≃ Fin 8,
      ∀ a c, p.rootDatum.pairing a.val c.val = CartanMatrix.E 8 (r a) (r c) := by
  let E := SeparableClosure F
  let ι : L →ₐ[F] E := IsSepClosed.lift
  let : Algebra L E := ι.toRingHom.toAlgebra
  let : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := F) L
  let pE := p.baseChange (F := E)
  let zE := (GroupScheme.baseChange (algebraBaseMap L E)).mapIso z ≪≫
    GaloisPointComparison.towerBaseChangeIso F L E G
  obtain ⟨r, hr⟩ := pE.exists_rootDatumEquiv_base_of_iso d.pinning.toSplitPinning zE
  let v : p.base.support ≃ d.Vertex :=
    (p.baseChangeSimpleEquiv (F := E)).trans (r.indexEquiv.subtypeEquiv hr)
  refine ⟨v.trans e, fun a c => ?_⟩
  have hp : d.cartan (v a) (v c) = p.rootDatum.pairing a.val c.val :=
    (r.comp (p.baseChangeRootDatumEquiv (F := E))).toHom.pairing
  exact hp.symm.trans (hE _ _)

end CartanTransport

/-- An anisotropic group isomorphic over a quintic extension to the given
quasi-split simply connected group of type `E₈` has a quintic-split maximal
torus if the two finite norm-one map results hold over the ground field. -/
def TypeE8QuinticTwistMaximalTorusReductionStatement : Prop :=
  ∀ (F L : Type u) [Field F] [CharZero F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L], Module.finrank F L = 5 →
    (∀ a : F, ∃ c : F, c ^ 2 = a) → (∀ a : F, ∃ c : F, c ^ 3 = a) →
    QuinticNormOneMapOfLieDimensionAtMostTwentyFive F L → QuinticNormOneMapOfRankAtMostFour F L →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
      (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8), IsSimplyConnected G → IsQuasiSplit G →
      (∀ a c, d.cartan a c = CartanMatrix.E 8 (e a) (e c)) →
      ∀ (H : GroupScheme (Spec (CommRingCat.of F))),
        let b := algebraBaseMap F L
        let B := GroupScheme.baseChange b
        (B.obj G ≅ B.obj H) → IsAnisotropic H →
        ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ H),
          IsMaximalTorus t ∧ IsAnisotropic T.toGrp ∧
            IsSplitTorus ((CommGroupScheme.baseChange b).obj T).toGrp

/-- The quasi-split form is split. Its actual isomorphism over the quintic
field transfers the split maximal torus and the numbered Cartan matrix. -/
theorem typeE8QuinticTwistMaximalTorusReduction : TypeE8QuinticTwistMaximalTorusReductionStatement.{u} := by
  intro F L _ _ _ _ _ _ hL hsq hcu hFirst hSecond G _ _ d e hG hqs hE H b B z han
  obtain ⟨S, s, hS, hs⟩ := quasiSplitTypeE8Splitting F G d e hG hE hqs
  have hGL : IsSimplyConnected (B.obj G) := isSimplyConnectedFieldExtension F L G hG
  have hHL : IsSimplyConnected (B.obj H) := IsSimplyConnected.of_iso z.symm hGL
  have hH := (isSimplyConnected_fieldExtension_iff (K := L) H).mp hHL
  let : Smooth G.X.hom := hG.isSemisimple.isConnectedReductive.smooth
  let : IsAffineHom H.X.hom := hH.isSemisimple.isConnectedReductive.isAffineHom
  let : Smooth H.X.hom := hH.isSemisimple.isConnectedReductive.smooth
  let Sₗ := (CommGroupScheme.baseChange b).obj S
  have hSL : IsSplitTorus Sₗ.toGrp := hS.baseChange b
  let sL : Sₗ.toGrp ⟶ B.obj G := B.map s
  have hsL : IsMaximalTorus sL := (maximalTorusBaseChange F L G S s hs.1 hs.2.1).mp hs
  obtain ⟨p⟩ := splitPinningExistence L (B.obj H) hHL.isSemisimple.isConnectedReductive Sₗ hSL
    (sL ≫ z.hom) (hsL.comp_iso z)
  obtain ⟨r, hr⟩ := exists_typeE8_numbering_of_split_baseChangeIso d e hE p z.symm
  exact typeE8QuinticMaximalTorus_of_normOneMaps F L hL hsq hcu H hH han p r hr hFirst hSecond

end Langlands.GroupScheme
