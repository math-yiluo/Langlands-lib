import Langlands.LinearAlgebra.RootDatumPathRootCount
import Langlands.GroupScheme.Rational.SmallAnisotropicInnerTypeA
import Langlands.GroupScheme.Rational.PrimeDegreeNormOneIsotropy
import Langlands.GroupScheme.Rational.TypeD5ClosedSubgroupRank
import Langlands.GroupScheme.Rational.TypeE6MarkedParabolicDimensions
import Langlands.GroupScheme.Rational.CentralIsogenySplitRank
import Langlands.GroupScheme.Reductive.IsogenyRootIndex
import Langlands.GroupScheme.Reductive.AbsoluteCartanClassificationProof
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof
import Langlands.GroupScheme.CentralIsogeny.AlmostSimpleTransfer
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.SimplyConnected.CoverExistenceProof
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof

/-!
# A norm-one torus in anisotropic groups of small dimension isotropic over a quintic extension

Over an infinite field `F` without extensions of degree `2`, `3` or `4`, with a Galois
extension `L / F` of degree `5`, an anisotropic absolutely almost simple group of dimension
at most `25` which becomes isotropic over `L` receives a finite homomorphism from the
norm-one torus of `L / F`: statement `SmallLieDimensionNormOneMapStatement`, proved by
`smallLieDimensionNormOneMap`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.GroupScheme

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

namespace TitsIndexData

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)

/-- An irreducible Cartan type has at least one vertex. -/
theorem nonempty_vertex_of_hasIrreducibleCartanType (h : d.HasIrreducibleCartanType) :
    Nonempty d.Vertex := by
  rcases h with ⟨n, hn, e, -⟩ | ⟨n, hn, e, -⟩ | ⟨n, hn, e, -⟩ | ⟨n, hn, e, -⟩ | ⟨e, -⟩ |
    ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact ⟨e.symm ⟨0, by omega⟩⟩
  · exact ⟨e.symm ⟨0, by omega⟩⟩
  · exact ⟨e.symm ⟨0, by omega⟩⟩
  · exact ⟨e.symm ⟨0, by omega⟩⟩
  · exact ⟨e.symm 0⟩
  · exact ⟨e.symm 0⟩
  · exact ⟨e.symm 0⟩
  · exact ⟨e.symm 0⟩
  · exact ⟨e.symm 0⟩

/-- A path of four vertices in a numbering matrix gives a path of four absolute simple
roots. -/
theorem exists_path_of_numbering {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (e : d.Vertex ≃ Fin n) (he : ∀ a b, d.cartan a b = M (e a) (e b))
    (w : Fin 4 → Fin n) (hw : Function.Injective w)
    (hM : ∀ l : Fin 3, M (w l.succ) (w l.castSucc) ≠ 0) :
    ∃ v : Fin 4 → d.Vertex, Function.Injective v ∧
      ∀ l : Fin 3, d.cartan (v l.succ) (v l.castSucc) ≠ 0 :=
  ⟨fun l => e.symm (w l), fun _ _ h => hw (e.symm.injective h), fun l => by
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
    exact hM l⟩

/-- A Dynkin diagram of irreducible type with at least five vertices contains a path of
four vertices. -/
theorem exists_path_of_hasIrreducibleCartanType (h : d.HasIrreducibleCartanType)
    (h5 : 5 ≤ Nat.card d.Vertex) :
    ∃ v : Fin 4 → d.Vertex, Function.Injective v ∧
      ∀ l : Fin 3, d.cartan (v l.succ) (v l.castSucc) ≠ 0 := by
  rcases h with ⟨n, -, e, he⟩ | ⟨n, -, e, he⟩ | ⟨n, -, e, he⟩ | ⟨n, -, e, he⟩ | ⟨e, he⟩ |
    ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · have hn : 5 ≤ n := by rwa [Nat.card_congr e, Nat.card_fin] at h5
    refine d.exists_path_of_numbering e he
      (fun l => ⟨l.val, lt_of_lt_of_le l.isLt (by omega)⟩)
      (fun a b hab => Fin.ext (Fin.mk.inj_iff.mp hab)) (fun l => ?_)
    have hl := l.isLt
    have h1 : (l.succ : Fin 4).val = l.val + 1 := rfl
    have h2 : (l.castSucc : Fin 4).val = l.val := rfl
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · have hn : 5 ≤ n := by rwa [Nat.card_congr e, Nat.card_fin] at h5
    refine d.exists_path_of_numbering e he
      (fun l => ⟨l.val, lt_of_lt_of_le l.isLt (by omega)⟩)
      (fun a b hab => Fin.ext (Fin.mk.inj_iff.mp hab)) (fun l => ?_)
    have hl := l.isLt
    have h1 : (l.succ : Fin 4).val = l.val + 1 := rfl
    have h2 : (l.castSucc : Fin 4).val = l.val := rfl
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · have hn : 5 ≤ n := by rwa [Nat.card_congr e, Nat.card_fin] at h5
    refine d.exists_path_of_numbering e he
      (fun l => ⟨l.val, lt_of_lt_of_le l.isLt (by omega)⟩)
      (fun a b hab => Fin.ext (Fin.mk.inj_iff.mp hab)) (fun l => ?_)
    have hl := l.isLt
    have h1 : (l.succ : Fin 4).val = l.val + 1 := rfl
    have h2 : (l.castSucc : Fin 4).val = l.val := rfl
    simp only [CartanMatrix.C, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · have hn : 5 ≤ n := by rwa [Nat.card_congr e, Nat.card_fin] at h5
    refine d.exists_path_of_numbering e he
      (fun l => ⟨l.val, lt_of_lt_of_le l.isLt (by omega)⟩)
      (fun a b hab => Fin.ext (Fin.mk.inj_iff.mp hab)) (fun l => ?_)
    have hl := l.isLt
    have h1 : (l.succ : Fin 4).val = l.val + 1 := rfl
    have h2 : (l.castSucc : Fin 4).val = l.val := rfl
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · exact d.exists_path_of_numbering e he ![0, 2, 3, 4] (by decide) (by decide)
  · exact d.exists_path_of_numbering e he ![0, 2, 3, 4] (by decide) (by decide)
  · exact d.exists_path_of_numbering e he ![0, 2, 3, 4] (by decide) (by decide)
  · rw [Nat.card_congr e, Nat.card_fin] at h5
    omega
  · rw [Nat.card_congr e, Nat.card_fin] at h5
    omega

/-- **The rank bound.** An absolutely almost simple group of dimension at most `25` has at
most four absolute simple roots. -/
theorem card_vertex_le_four_of_dimension_le (habs : IsAbsolutelyAlmostSimple G)
    (hdim : Lie.dimension G ≤ 25) : Nat.card d.Vertex ≤ 4 := by
  classical
  by_contra hcon
  have h5 : 5 ≤ Nat.card d.Vertex := by omega
  obtain ⟨v, hv, hadj⟩ := d.exists_path_of_hasIrreducibleCartanType
    (absolutelyAlmostSimpleCartanClassification k G d habs) h5
  let p := d.pinning
  let q := p.toSplitPinning
  let : LocallyOfFiniteType
      ((GroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).obj G).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom _)
    infer_instance
  let : IsClosedImmersion ((GroupScheme.baseChange
      (algebraBaseMap k (SeparableClosure k))).map p.inclusion).hom.hom.left :=
    p.isMaximalTorus.2.1
  let := p.isReduced
  have hfin := p.isRootDatum.pairing_isFiniteCartan p.isSplitTorus p.base
  have hneg : ∀ i ∈ p.base.support, ∀ j ∈ p.base.support, i ≠ j →
      p.rootDatum.pairing i j ≤ 0 :=
    fun i hi j hj hij => hfin.offDiag_nonpos ⟨i, hi⟩ ⟨j, hj⟩
      (fun h => hij (congrArg Subtype.val h))
  have hroots : 2 * (p.base.support.card + 6) ≤ Nat.card q.rootIndex :=
    Langlands.LinearAlgebra.PathRootCount.two_mul_card_support_add_six_le
      (P := p.rootDatum) (b := p.base) hneg (fun l => (v l).val)
      (fun a b h => hv (Subtype.ext h)) (fun l => (v l).property) hadj
  have hcard : p.base.support.card = Nat.card d.Vertex := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let : IsAffineHom q.torus.toGrp.X.hom := q.isSplitTorus.isAffineHom
  have hd : Lie.dimension ((GroupScheme.baseChange
      (algebraBaseMap k (SeparableClosure k))).obj G) =
      Lie.dimension q.torus.toGrp + Nat.card q.rootIndex :=
    q.isRootDatum.finrank_lie_eq_torus_add_card q.isConnectedReductive q.isSplitTorus
      q.isMaximalTorus
  have hle : Nat.card d.Vertex ≤ Lie.dimension q.torus.toGrp := q.card_base_le_torusDimension
  have hext : Lie.dimension ((GroupScheme.baseChange
      (algebraBaseMap k (SeparableClosure k))).obj G) = Lie.dimension G :=
    Lie.dimension_fieldExtension (L := SeparableClosure k) G
  omega

end TitsIndexData

/-- **A finite map from the quintic norm-one torus.** Let `F` be an infinite field
without extensions of degree `2`, `3` or `4` and `L / F` a Galois extension of degree `5`.
Every anisotropic absolutely almost simple group `D` over `F` of dimension at most `25`
which is isotropic over `L` receives a finite homomorphism from the norm-one torus of
`L / F`. -/
def SmallLieDimensionNormOneMapStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Infinite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L], Module.finrank F L = 5 → HasNoExtensionOfDegreeAtMostFour F →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom D.X.hom]
      [LocallyOfFiniteType D.X.hom], IsAbsolutelyAlmostSimple D → IsAnisotropic D →
      Lie.dimension D ≤ 25 →
      ¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap F L)).obj D) →
        ∃ n : (WeilGm.normOneCommGroupScheme (CommRingCat.of F) L).toGrp ⟶ D,
          IsFinite n.hom.hom.left

theorem smallLieDimensionNormOneMap : SmallLieDimensionNormOneMapStatement.{u} := by
  intro F L _ _ _ _ _ _ hL hF D _ _ habs han hdim hiso
  let b := algebraBaseMap F L
  let B := GroupScheme.baseChange b
  have hss : IsSemisimple D := habs.1.isSemisimple
  let : Smooth D.X.hom := hss.isConnectedReductive.smooth
  obtain ⟨C, π, hπ⟩ := simplyConnectedCoverExistence F D hss
  have hsc := hπ.isSimplyConnected
  have hredC := hsc.isSemisimple.isConnectedReductive
  let : IsAffineHom C.X.hom := hredC.isAffineHom
  let : Smooth C.X.hom := hredC.smooth
  have hci := hπ.isCentralIsogeny
  have hanC : IsAnisotropic C := by
    change splitRank C = 0
    rw [hci.splitRank_eq]
    exact han
  have hisoC : ¬ IsAnisotropic (B.obj C) := by
    intro h
    apply hiso
    change splitRank (B.obj D) = 0
    rw [← (hci.baseChange b).splitRank_eq]
    exact h
  have hscA := isSimplyConnectedFieldExtension F (AlgebraicClosure F) C hsc
  have hredA := hscA.isSemisimple.isConnectedReductive
  have habsC : IsAbsolutelyAlmostSimple C :=
    ⟨IsAlmostSimple.of_isCentralIsogeny π hci habs.1 hredC.smooth hredC.connectedSpace,
      IsAlmostSimple.of_isCentralIsogeny _ (hci.baseChange (toAlgebraicClosure F)) habs.2
        hredA.smooth hredA.connectedSpace⟩
  have hdimC : Lie.dimension C ≤ 25 := by
    have h : Lie.dimension C = Lie.dimension D :=
      Lie.finrank_kernel_eq_of_isogeny π hci.isIsogeny
    omega
  obtain ⟨d⟩ := titsIndexExistence F C hsc.isSemisimple
  have hcard := d.card_vertex_le_four_of_dimension_le habsC hdimC
  have hne : Nonempty d.pinning.rootIndex :=
    (d.nonempty_vertex_of_hasIrreducibleCartanType
      (absolutelyAlmostSimpleCartanClassification F C d habsC)).map Subtype.val
  have hA : d.HasInnerTypeA 4 := d.hasInnerTypeA_four_of_card_le_four hF hanC hne hcard
  obtain ⟨i, hi, -⟩ := exists_maximalNormOneTorus_of_anisotropic_innerTypeA_prime F L 4
    (by norm_num) hL d hsc hanC hA hisoC
  let : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : IsFinite π.hom.hom.left := hci.isFinite
  refine ⟨i ≫ π, ?_⟩
  change IsFinite (i.hom.hom.left ≫ π.hom.hom.left)
  infer_instance

end Langlands.GroupScheme
