import Langlands.GroupScheme.WeilMatrixNormOneRankStatement
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.AffineWeilDynamicTransport
import Langlands.GroupScheme.Torus.AffineWeilRestrictionTorus
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.TorusCentralizerQuasiSplit
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Reductive.SpecialLinearPinningProof
import Langlands.GroupScheme.CentralSimpleSplitNormOne
import Langlands.GroupScheme.Rational.AffineWeilSplitRankProof
import Langlands.GroupScheme.SimplyConnected.MatrixNormOneSplitRankProof

/-! # Quasi-splitness via centralizers under Weil restriction -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite
  CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme
namespace AffineWeil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section Centralizer
variable {k E : Type u} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
  {G : GroupScheme (Spec (CommRingCat.of E))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private theorem centralizer_of_testPointsEquiv (χ : (Gm (Spec (CommRingCat.of E))).toGrp ⟶ G)
    (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ (groupScheme k E G).X)
    (h : testPointsEquiv k E G T x ∈ (Dynamic.centralizer χ).carrier _) :
    x ∈ (Dynamic.centralizer (cocharacter k E χ)).carrier _ := by
  rw [Dynamic.mem_centralizer] at h ⊢
  apply (testPointsEquiv k E G _).injective
  rw [testPointsEquiv_orbit, h, testPointsEquiv_naturality, gmComparison, lift_fst_assoc]

private theorem counit_centralizer (χ : (Gm (Spec (CommRingCat.of E))).toGrp ⟶ G)
    {Z : Over (Spec (CommRingCat.of E))} (x : groundTest k E Z ⟶ (groupScheme k E G).X)
    (h : x ∈ (Dynamic.centralizer (cocharacter k E χ)).carrier _) :
    counit k E Z ≫ testPointsEquiv k E G _ x ∈ (Dynamic.centralizer χ).carrier _ := by
  rw [Dynamic.mem_centralizer] at h ⊢
  rw [← counit_testPointsEquiv_gmSplit_orbit, h, gmSplit, lift_fst_assoc,
    testPointsEquiv_naturality, ← Category.assoc, counit_naturality, Category.assoc]

private theorem centralizer_of_standard (C : CommAlgCat.{u} (CommRingCat.of k))
    (χ : (Gm (Spec (CommRingCat.of E))).toGrp ⟶ G)
    {x : standardTest k C ⟶ (groupScheme k E G).X}
    (h : x ∈ (Dynamic.centralizer (cocharacter k E χ)).carrier _) :
    testPointsEquiv k E G _ x ∈ (Dynamic.centralizer χ).carrier _ := by
  rw [← counit_testPointsEquiv_unit C x]
  exact counit_centralizer χ _ ((Dynamic.centralizer (cocharacter k E χ)).comp_mem _ h)

/-- The restriction of a representative of the centralizer represents the
centralizer of the transferred cocharacter on all test schemes. -/
theorem isRepresentedBy_map_centralizer {P : GroupScheme (Spec (CommRingCat.of E))}
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    (χ : (Gm (Spec (CommRingCat.of E))).toGrp ⟶ G)
    {f : P ⟶ G} (hf : (Dynamic.centralizer χ).IsRepresentedBy f) :
    (Dynamic.centralizer (cocharacter k E χ)).IsRepresentedBy (map k E f) := by
  have := hf.1
  refine ⟨inferInstance, range_map_eq f hf.2 (centralizer_of_testPointsEquiv χ)
    (Corepresented.centralizerHom (cocharacter k E χ))
    (Corepresented.isRepresentedBy_centralizerHom _).2 (centralizer_of_standard _ χ ?_)⟩
  rw [← (Corepresented.isRepresentedBy_centralizerHom (cocharacter k E χ)).2]
  exact SubgroupFunctor.mem_range.2 ⟨𝟙 _, Category.id_comp _⟩

end Centralizer

/-- Finite separable Weil restriction preserves quasi-splitness. -/
theorem isQuasiSplit_restriction (k E : Type u) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [Algebra.IsSeparable k E]
    (G : GroupScheme (Spec (CommRingCat.of E))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hq : IsQuasiSplit G) : IsQuasiSplit (groupScheme k E G) := by
  have hG := hq.isConnectedReductive
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨A, a, C, c, ha, hc, hclosed, ht⟩ := quasiSplitTorusCentralizerExistence E G hq
  obtain ⟨ν, hν⟩ := ha.isSplitSubtorus.1.exists_cocharacter_centralizer a
  have : IsAffineHom C.X.hom := hclosed.isAffineHom
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have := ht.smooth
  rw [← hν] at hc
  apply IsSplitTorus.isQuasiSplit_of_torusCentralizer (A := Gm (Spec (CommRingCat.of k)))
    isSplitTorus_gm (isConnectedReductive_restriction k E G hG)
    (cocharacter k E (CommGroupScheme.groupHom ν ≫ a)) (map k E c) _ (isTorus_restriction k E C ht)
  rw [torusCentralizer_gm_eq_dynamicCentralizer]
  exact isRepresentedBy_map_centralizer _ hc

end AffineWeil

open CentralSimple CentralSimpleUnits

private theorem matrix_quasiSplit (E : Type u) [Field E] (n : ℕ) [NeZero n] :
    IsQuasiSplit (normOne E (Matrix (Fin n) (Fin n) E)) := by
  let B := Matrix (Fin n) (Fin n) E
  have hd : reducedDegree E B = n := by
    apply Nat.mul_self_inj.mp
    rw [← finrank_eq_reducedDegree_mul_self E B]
    simp [B, Module.finrank_matrix]
  have chart : E ⊗[E] B ≃ₐ[E] Matrix (Fin (reducedDegree E B)) (Fin (reducedDegree E B)) E := by
    rw [hd]
    exact Algebra.TensorProduct.lid E B
  apply IsQuasiSplit.of_iso (Splitting.groundIso E B chart)
  rw [hd]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨p, _⟩ := SpecialLinear.FinSucc.exists_splitPinning n E
    apply p.isSplitTorus.isQuasiSplit_of_torusCentralizer p.isConnectedReductive
      p.inclusion p.inclusion _ p.isSplitTorus.isTorus
    exact ⟨p.isMaximalTorus.2.1.mono_overHom, (maximalTorusCentralizer E _ p.isConnectedReductive _
      p.inclusion p.isMaximalTorus).symm⟩

/-- The restricted split matrix model is quasi-split of the expected rank. -/
theorem weilMatrixNormOneRank : WeilMatrixNormOneRankStatement.{u} := by
  intro k E _ _ _ _ _ n _
  have h := matrix_quasiSplit E n
  exact ⟨AffineWeil.isQuasiSplit_restriction k E _ h,
    (affineWeilSplitRank k E _ h.isConnectedReductive).trans (matrixNormOneSplitRank E E n)⟩

end Langlands.GroupScheme
