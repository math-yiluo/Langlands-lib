import Langlands.Representation.Shahidi.LeviEmbeddedProduct
import Langlands.Representation.AffineGeneric.Supercuspidality
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Langlands.Representation.Classification.LeftCuspidalDerivative.Pieces
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.Representation.CuspidalSupport.AssociationForwardHomSupport
import Langlands.Representation.CuspidalSupport.IrreducibleLeviAdmissibilityProof
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Parabolic.FiniteLengthFunctorProof
import Langlands.Representation.Whittaker.FiniteProductCriterion

/-! # Embedding a non-supercuspidal generic representation in a binary product -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis

universe uF uV
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := localCoefficientGammaTopologicalRing T
private local instance fieldGLGroup (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T).generalLinearTopologicalGroup d

set_option hygiene false in
local notation "Rep[" i "]" => SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (i + 1) F.Carrier)

variable {n : ℕ} (S : Rep[n]) (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- The two positive ranks sum to the original rank. Both inducing
representations are generic for the same additive character. -/
def HasGenericBinaryEmbedding : Prop :=
  ∃ (b c : ℕ) (h : n = b+1+c) (B : Rep[b]) (C : Rep[c]),
    IsGeneric ψ b B.representation ∧ IsGeneric ψ c C.representation ∧
      EmbedsInTwoBlockProduct F B C (h ▸ S)

private theorem exists_binary_jacquet (hadm : S.IsAdmissible)
    (hsc : ¬ GeneralLinear.IsSupercuspidal S.representation) :
    ∃ D : BlockShape (n+1), D.length = 2 ∧ Nontrivial (D.JacquetModule S.representation) := by
  by_contra! h
  apply hsc
  refine ⟨hadm, fun D hD g => ?_⟩
  apply (Jacquet.coinvariants_conj_subsingleton_iff S.representation (D.unipotentSubgroup F.Carrier) g).mpr
  have hlen := AffineGeneric.two_le_length_of_parabolic_ne_top D hD
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < D.cuts.card by rw [D.cuts_card]; omega)
  let B := (BlockShape.cutEquiv (n+1)).symm ({i} : Finset (Fin (n+1-1)))
  have hb : B.cuts = {i} := BlockShape.cuts_cutEquiv_symm _
  have hB : B.length = 2 := by
    have he := B.cuts_card
    rw [hb, Finset.card_singleton] at he
    omega
  have hle : B.unipotentSubgroup F.Carrier ≤ D.unipotentSubgroup F.Carrier :=
    Aubert.unipotentSubgroup_le_of_cuts_subset (by rw [hb]; exact Finset.singleton_subset_iff.mpr hi)
  have hsmall : Subsingleton (Jacquet.Coinvariants S.representation (B.unipotentSubgroup F.Carrier)) := by
    have hs : Subsingleton (B.JacquetModule S.representation) := h B hB
    let e := B.jacquetModuleEquiv S.representation
    exact ⟨fun x y => e.symm.injective (hs.elim _ _)⟩
  have hrel : Jacquet.relations S.representation (B.unipotentSubgroup F.Carrier) ≤
      Jacquet.relations S.representation (D.unipotentSubgroup F.Carrier) := by
    rw [Jacquet.relations_eq_span, Submodule.span_le]
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact Jacquet.sub_mem_relations S.representation _ ⟨u.val, hle u.property⟩ v
  exact (FiniteTensor.subsingleton_coinvariants_iff _ _).mpr fun v =>
    hrel ((FiniteTensor.subsingleton_coinvariants_iff _ _).mp hsmall v)

set_option maxHeartbeats 1500000 in
private theorem exists_embedding_of_jacquet (hS : S.IsIrreducible)
    (D : BlockShape (n+1)) (hD : Nontrivial (D.JacquetModule S.representation)) :
    ∃ A : ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (D.size i) F.Carrier),
      (∀ i, (A i).IsIrreducible) ∧ (∀ i, (A i).IsAdmissible) ∧
      ∃ j : S.representation.IntertwiningMap
        ((T).normalizedProductInduced D (fun i => (A i).representation)), Function.Injective j := by
  let J := ((T).normalizedJacquetFunctor D).obj S
  let : Nontrivial J := hD
  have hJ : J.HasFiniteLength := (Parabolic.normalizedParabolicFiniteLength.{uF,max uF uV} F T).2
    (n+1) D S (SmoothRep.hasFiniteLength_of_isIrreducible hS)
  obtain ⟨Z, hZ, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hJ
  have hZa := CuspidalSupport.irreducibleLeviAdmissibility F T (n+1) D Z hZ
  obtain ⟨A, hA, ha, ⟨e⟩⟩ := CuspidalSupport.padicLeviAdmissibleFactorization.{uF,max uF uV}
    p F T (n+1) (Nat.succ_pos n) D Z hZ hZa
  have hq₀ : SmoothRep.hom q ≠ 0 := by
    let : Nontrivial Z := CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible Z.representation hZ
    obtain ⟨z,hz⟩ := exists_ne (0 : Z)
    obtain ⟨x,rfl⟩ := hq z
    intro h
    apply hz
    rw [h]
    rfl
  obtain ⟨j,hj⟩ := CuspidalSupport.exists_ne_zero_to_normalizedParabolicInduced T D S.representation
    S.isSmooth Z.representation (SmoothRep.hom q) hq₀
  let := hS
  have hi := (Representation.IsIrreducible.injective_or_eq_zero j).resolve_right hj
  let E := (T).normalizedParabolicInducedEquiv D e
  exact ⟨A,hA,ha,E.toIntertwiningMap.comp j, E.injective.comp hi⟩

set_option maxHeartbeats 2200000 in
private theorem binary_of_jacquet {b c : ℕ} (S : Rep[b+1+c])
    (hS : IsGeneric ψ (b+1+c) S.representation)
    (hD : Nontrivial ((twoBlockShape b c).JacquetModule S.representation)) :
    HasGenericBinaryEmbedding F S ψ := by
  let D := twoBlockShape b c
  obtain ⟨A, hA, ha, j, hj⟩ := exists_embedding_of_jacquet.{uF,uV} F S hS.1 D hD
  obtain ⟨ℓ,hℓ⟩ := hS.2.2
  let X := ((T).normalizedProductInductionFunctor D).obj A
  obtain ⟨L,hL⟩ := (T).exists_glFunctional_extension (b+1+c) j hj X.isSmooth ψ ℓ
  have hL₀ : L.val ≠ 0 := by
    intro h
    apply hℓ
    rw [← hL, h, LinearMap.zero_comp]
  have h := (hasStandardFunctional_finiteProduct_iff.{uF,uV} T ψ (b+1+c) D A).mp ⟨L,hL₀⟩
  let B : Rep[b] := A 0
  let C : Rep[c] := A 1
  refine ⟨b,c,rfl,B,C,⟨hA 0,ha 0,?_⟩,⟨hA 1,ha 1,?_⟩,?_⟩
  · rw [← entrywiseCharacter_eq_standardCharacter]
    exact h 0
  · rw [← entrywiseCharacter_eq_standardCharacter]
    exact h 1
  · have e (i : Fin 2) : (A i).representation.Equiv (pairFamily B.representation C.representation i) := by
      refine Fin.cases (motive := fun k => (A k).representation.Equiv (pairFamily B.representation C.representation k)) (Representation.Equiv.refl _) ?_ i
      intro k
      exact Fin.cases (motive := fun t => (A t.succ).representation.Equiv (pairFamily B.representation C.representation t.succ)) (Representation.Equiv.refl _) finZeroElim k
    let E := (T).normalizedProductInducedEquiv D e
    exact ⟨E.toIntertwiningMap.comp j, E.injective.comp hj⟩

/-- Every generic representation which is not supercuspidal embeds into
an induced product of two smaller generic representations. -/
theorem hasGenericBinaryEmbedding (hS : IsGeneric ψ n S.representation)
    (hsc : ¬ GeneralLinear.IsSupercuspidal S.representation) :
    HasGenericBinaryEmbedding F S ψ := by
  obtain ⟨D,hD,hn⟩ := exists_binary_jacquet.{uF,uV} F S hS.2.1 hsc
  obtain ⟨a,k,ha,hk,he,rfl⟩ := Classification.LeftCuspidalDerivative.exists_eq_ofPair D hD
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have en : n = b+1+c := by omega
  subst n
  exact binary_of_jacquet.{uF,uV} F ψ S hS hn

end Langlands.Shahidi
