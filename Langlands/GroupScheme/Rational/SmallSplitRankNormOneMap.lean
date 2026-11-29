import Langlands.GroupScheme.Rational.SmallAnisotropicInnerTypeA
import Langlands.GroupScheme.Rational.PrimeDegreeNormOneIsotropy
import Langlands.GroupScheme.Rational.TypeD5ClosedSubgroupRank
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.RelativeRoots
import Langlands.GroupScheme.Reductive.TitsIndexCartanIsoComparison
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof
import Langlands.GroupScheme.Reductive.SplitRankZeroIsomorphism
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof

/-!
# A norm-one torus in small anisotropic groups split by a quintic extension

Over an infinite field `F` without extensions of degree `2`, `3` or `4`, with a Galois
extension `L / F` of degree `5`, an anisotropic simply connected group with a nonidentity
point which is split of rank at most `4` over `L` contains the norm-one torus of `L / F` as
a maximal torus: statement `SmallSplitRankNormOneMapStatement`, proved by
`smallSplitRankNormOneMap`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.GroupScheme

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

section Split

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- A connected reductive group with a split maximal torus and a nonidentity point is
isotropic. -/
theorem not_isAnisotropic_of_hasSplitMaximalTorus_of_hasNontrivialPoints
    (hG : IsConnectedReductive G) (hs : HasSplitMaximalTorus G) (hn : HasNontrivialPoints G) :
    ¬ IsAnisotropic G := by
  intro han
  obtain ⟨T, t, hT, ht⟩ := hs
  let := hG.isAffineHom
  have hsub : IsSplitSubtorus t := ⟨hT, ht.2.1⟩
  have hroot : roots t = ∅ := han.roots_eq_empty hsub
  have hiso : IsIso t := hG.isIso_of_roots_eq_empty hT ht hroot
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  have hI' : IsEmpty I := han.isEmpty_of_isSplitSubtorus hsub I e
  obtain ⟨U, x, hx⟩ :=
    (hasNontrivialPoints_iff_of_iso ((asIso t).symm ≪≫ e)).mp hn
  exact hx ((splitTorus.pointsEquiv I U).injective (Subsingleton.elim _ _))

/-- The split rank of a group with a split maximal torus is the dimension of that torus. -/
theorem splitRank_eq_torusDimension_of_split_maximalTorus
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) (ht : IsMaximalTorus t) (hG : IsConnectedReductive G) :
    haveI := hT.isAffineHom
    splitRank G = (Lie.dimension T.toGrp : ℕ∞) := by
  let := hT.isAffineHom
  have ht' := ht.isMaximalSplitTorus hT
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let := (isSplitTorus_splitTorus I :
    IsSplitTorus (splitTorus (Spec (CommRingCat.of k)) I)).isAffineHom
  have hd := (Lie.targetEquiv e k).finrank_eq.trans (splitTorus.finrank_lieKernel I k)
  change Lie.dimension T.toGrp = _ at hd
  rw [hd]
  exact ((maximalSplitTorusConjugacy k G hG).2 T t ht' I e).symm

/-- The split rank of a split simply connected group is the number of simple roots of a
pinning. -/
theorem SplitPinning.splitRank_eq_card_base [IsAffineHom G.X.hom]
    (p : SplitPinning G) (hG : IsSimplyConnected G) :
    splitRank G = (Nat.card p.base.support : ℕ∞) := by
  rw [splitRank_eq_torusDimension_of_split_maximalTorus p.inclusion p.isSplitTorus
    p.isMaximalTorus p.isConnectedReductive, p.torusDimension_eq_card_base_of_isSimplyConnected hG]

end Split

section Vertices

variable {F L : Type u} [Field F] [Field L] [Algebra F L] [Algebra.IsSeparable F L]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The simple roots of a split pinning over a separable extension correspond to the
absolute simple roots of the Tits index data. -/
theorem TitsIndexData.nonempty_base_support_equiv_vertex (d : TitsIndexData G)
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F L)).obj G)) :
    Nonempty (p.base.support ≃ d.Vertex) := by
  let E := SeparableClosure F
  let emb : L →ₐ[F] E := IsSepClosed.lift
  let : Algebra L E := emb.toRingHom.toAlgebra
  let : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (emb.commutes x).symm
  let : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := F) L
  let pE := p.baseChange (F := E)
  let zE := GaloisPointComparison.towerBaseChangeIso F L E G
  obtain ⟨r, hr⟩ := pE.exists_rootDatumEquiv_base_of_iso d.pinning.toSplitPinning zE
  exact ⟨(p.baseChangeSimpleEquiv (F := E)).trans (r.indexEquiv.subtypeEquiv hr)⟩

end Vertices

/-- **A finite map from the quintic norm-one torus.** Let `F` be an infinite field
without extensions of degree `2`, `3` or `4` and `L / F` a Galois extension of degree `5`.
Every anisotropic simply connected group `D` over `F` with a nonidentity point, which over
`L` has a split maximal torus and split rank at most `4`, receives a finite homomorphism
from the norm-one torus of `L / F`. -/
def SmallSplitRankNormOneMapStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Infinite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L], Module.finrank F L = 5 → HasNoExtensionOfDegreeAtMostFour F →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))), IsSimplyConnected D → IsAnisotropic D →
      HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj D) →
      splitRank ((GroupScheme.baseChange (algebraBaseMap F L)).obj D) ≤ 4 →
      HasNontrivialPoints D →
        ∃ n : (WeilGm.normOneCommGroupScheme (CommRingCat.of F) L).toGrp ⟶ D,
          IsFinite n.hom.hom.left

/-- The finite map can be taken to be the inclusion of a maximal torus. -/
theorem exists_maximalNormOneTorus_of_splitRank_le_four
    (F L : Type u) [Field F] [Infinite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (hL : Module.finrank F L = 5) (hF : HasNoExtensionOfDegreeAtMostFour F)
    (D : GroupScheme (Spec (CommRingCat.of F))) (hsc : IsSimplyConnected D)
    (han : IsAnisotropic D)
    (hs : HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj D))
    (hrank : splitRank ((GroupScheme.baseChange (algebraBaseMap F L)).obj D) ≤ 4)
    (hn : HasNontrivialPoints D) :
    ∃ n : (WeilGm.normOneCommGroupScheme (CommRingCat.of F) L).toGrp ⟶ D,
      IsMaximalTorus n := by
  let B := GroupScheme.baseChange (algebraBaseMap F L)
  have hred := hsc.isSemisimple.isConnectedReductive
  let : IsAffineHom D.X.hom := hred.isAffineHom
  let : Smooth D.X.hom := hred.smooth
  have hscL : IsSimplyConnected (B.obj D) := isSimplyConnectedFieldExtension F L D hsc
  have hredL := hscL.isSemisimple.isConnectedReductive
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F L
  have hnL : HasNontrivialPoints (B.obj D) :=
    (hasNontrivialPoints_baseChange_iff D (algebraBaseMap F L)).mpr hn
  have hiso : ¬ IsAnisotropic (B.obj D) :=
    not_isAnisotropic_of_hasSplitMaximalTorus_of_hasNontrivialPoints hredL hs hnL
  obtain ⟨T, t, hT, ht⟩ := hs
  obtain ⟨p⟩ := splitPinningExistence L (B.obj D) hredL T hT t ht
  obtain ⟨d⟩ := titsIndexExistence F D hsc.isSemisimple
  obtain ⟨v⟩ := d.nonempty_base_support_equiv_vertex p
  have hrk : splitRank (B.obj D) = (Nat.card d.Vertex : ℕ∞) := by
    rw [p.splitRank_eq_card_base hscL, Nat.card_congr v]
  have hcard : Nat.card d.Vertex ≤ 4 := by
    rw [hrk] at hrank
    exact_mod_cast hrank
  have hpos : Nat.card d.Vertex ≠ 0 := by
    intro h0
    apply hiso
    change splitRank (B.obj D) = 0
    rw [hrk, h0]
    rfl
  have hne : Nonempty d.pinning.rootIndex := by
    have : Nonempty d.Vertex := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hpos Nat.card_of_isEmpty
    exact ⟨this.some.val⟩
  have hA : d.HasInnerTypeA 4 := d.hasInnerTypeA_four_of_card_le_four hF han hne hcard
  obtain ⟨i, hi, -⟩ := exists_maximalNormOneTorus_of_anisotropic_innerTypeA_prime F L 4
    (by norm_num) hL d hsc han hA hiso
  exact ⟨i, hi⟩

theorem smallSplitRankNormOneMap : SmallSplitRankNormOneMapStatement.{u} := by
  intro F L _ _ _ _ _ _ hL hF D hsc han hs hrank hn
  obtain ⟨n, hn'⟩ :=
    exists_maximalNormOneTorus_of_splitRank_le_four F L hL hF D hsc han hs hrank hn
  let : IsClosedImmersion n.hom.hom.left := hn'.2.1
  exact ⟨n, inferInstance⟩

end Langlands.GroupScheme
