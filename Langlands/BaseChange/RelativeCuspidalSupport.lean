import Langlands.BaseChange.RelativeCuspidalInduction
import Langlands.Representation.Classification.ProductLeviCuspidalJacquetAssembly
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Parabolic.RefinedInductionTensorProof
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Tensor.SmoothSubquotients

/-! # Supercuspidal supports of constituents of relative cuspidal induction -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Parabolic CuspidalSupport Classification
open ProductLeviCuspidalJacquetAssembly
open PadicField.TopologicalData
open WeylBranchPieces (IsSubquotient)

universe v z

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

set_option backward.isDefEq.respectTransparency.types false

private def blockProductEquiv
    (A : letI := T.topology
      ∀ (i : Fin B.length) (j : Fin (S i).length),
        SmoothRep.{0,v,z} ℂ (GeneralLinear ((S i).size j) E.Carrier)) :
    letI := T.topology
    (RefinedInductionTensor.externalRepresentation E T B S
      (fun i => FiniteTensor.externalSmoothObject (A i))).Equiv
      (FiniteTensor.external fun i =>
        ((T.normalizedProductInductionFunctor (S i)).obj (A i)).representation) := by
  let := T.topology
  exact Representation.Equiv.refl _

private def relativeInductionEquivBlockTensor
    {X : Type z} [AddCommGroup X] [Module ℂ X]
    (ξ : Representation ℂ ((B.flatten S).Levi E.Carrier) X)
    (A : RefinedInductionTensor.Factors.{v,z} E T B S)
    (e : letI := T.topology
      (twist (relativeLeviHalfModulus T B S)⁻¹ ξ).Equiv
        ((FiniteTensor.external fun i => (A i).representation).comp
          (flattenedLeviProductEquiv E.Carrier B S).toMonoidHom)) :
    letI := T.topology
    letI := T.leviTopologicalGroup B
    (Induction.smoothInduced (relParabolic E.Carrier B (B.flatten S))
      (ξ.comp (relProjection E.Carrier B (B.flatten S)))).Equiv
      (RefinedInductionTensor.externalRepresentation E T B S A) := by
  let := T.topology
  let := T.leviTopologicalGroup B
  let eT := (refinedInductionTensor.{v,z} p E T n B S A).some.1
  exact (relativeInductionEquiv T B S ξ).trans
    ((normalizedRefinedInducedCongr T B S (inducingEquiv T B S e)).trans eT)

set_option maxHeartbeats 2000000 in
/-- A relative unnormalized induction of an irreducible cuspidal coefficient
decomposes into normalized products of supercuspidals in the coarse blocks. -/
theorem relativeCuspidalInductionBlockProducts (hn : 0 < n)
    {X : Type z} [AddCommGroup X] [Module ℂ X]
    (ξ : Representation ℂ ((B.flatten S).Levi E.Carrier) X)
    (hξ : ξ.IsIrreducible) (hc : letI := T.topology; IsLeviCuspidal (B.flatten S) ξ) :
    letI := T.topology
    letI := T.leviTopologicalGroup B
    ∃ A : ∀ (i : Fin B.length) (j : Fin (S i).length),
        SupercuspidalRep.{v,z} (F := E.Carrier) (n := (S i).size j),
      Nonempty ((Induction.smoothInduced (relParabolic E.Carrier B (B.flatten S))
        (ξ.comp (relProjection E.Carrier B (B.flatten S)))).Equiv
          (FiniteTensor.external fun i =>
            ((T.normalizedProductInductionFunctor (S i)).obj
              (fun j => (A i j).obj)).representation)) := by
  let := T.topology
  let := T.leviTopologicalGroup B
  let := T.valuativeRel
  let := T.localField
  let χ := (relativeLeviHalfModulus T B S)⁻¹
  have hcuspidal : IsLeviCuspidal (B.flatten S) (twist χ ξ) :=
    (relativeCuspidalInductionNormalization T B S X ξ).1.mpr hc
  obtain ⟨D, ⟨eD⟩⟩ := padicLeviCuspidalFactorization.{v,z,z} p E T n hn (B.flatten S)
    (SmoothRep.of (twist χ ξ) hcuspidal.1.1) ((isIrreducible_twist_iff χ ξ).mpr hξ) hcuspidal
  let rank_eq (i : Fin B.length) (j : Fin (S i).length) :=
    B.flatten_size_flattenBlockEquiv S ⟨i, j⟩
  let A (i : Fin B.length) (j : Fin (S i).length) :
      SupercuspidalRep.{v,z} (F := E.Carrier) (n := (S i).size j) :=
    ⟨rank_eq i j ▸ (D (B.flattenBlockEquiv S ⟨i, j⟩)).obj,
      supercuspidalProperty_cast T (rank_eq i j) (D (B.flattenBlockEquiv S ⟨i, j⟩))⟩
  let L : RefinedInductionTensor.Factors.{v,z} E T B S :=
    fun i => FiniteTensor.externalSmoothObject (fun j => (A i j).obj)
  let e : (twist χ ξ).Equiv
      ((FiniteTensor.external fun i => (L i).representation).comp
        (flattenedLeviProductEquiv E.Carrier B S).toMonoidHom) :=
    eD.trans (FiniteTensor.flattenedTensorRegroupEquiv E T B S (fun k => (D k).obj))
  exact ⟨A, ⟨(relativeInductionEquivBlockTensor T B S ξ L e).trans
    (blockProductEquiv T B S (fun i j => (A i j).obj))⟩⟩

set_option maxHeartbeats 1000000 in
/-- A constituent of the external tensor of normalized block products has
the support of the inducing supercuspidals in each coarse coordinate. -/
theorem normalizedBlockProducts_blockSupports
    (C : letI := T.topology
      ∀ i j, SupercuspidalRep.{v,z} (F := E.Carrier) (n := (S i).size j)) :
    letI := T.topology
    letI := T.leviTopologicalGroup B
    ∀ (A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E.Carrier)),
      (∀ i, (A i).IsIrreducible) →
      IsSubquotient (FiniteTensor.external fun i =>
        ((T.normalizedProductInductionFunctor (S i)).obj (fun j => (C i j).obj)).representation)
        (FiniteTensor.external fun i => (A i).representation) →
      ∀ i, T.IsSupercuspidalSupport ((A i).universeLift.{v})
        (Multiset.ofList (List.ofFn fun j =>
          (⟨(S i).size j, (S i).positive j, (C i j).isoClass⟩ : CuspidalDatum.{z,v} T))) := by
  let := T.topology
  intro A hA h i
  let J (j : Fin B.length) := (T.normalizedProductInductionFunctor (S j)).obj
    (fun k => (C j k).obj)
  have hi : IsSubquotient (J i).representation (A i).representation :=
    FiniteTensor.isSubquotient_factor_of_external _ _ hA h i
  let d (i : Fin B.length) (j : Fin (S i).length) : CuspidalDatum.{z,v} T :=
    ⟨(S i).size j, (S i).positive j, (C i j).isoClass⟩
  refine ⟨(S i).length, d i, rfl, (S i).sum_eq, C i, fun _ => rfl,
    (SmoothRep.isIrreducible_universeLift_iff (A i)).mpr (hA i), ?_⟩
  exact SmoothRep.isSubquotient_iff_representation.mpr
    (hi.of_equiv_right ((A i).universeLiftEquiv.{v}))

set_option maxHeartbeats 1000000 in
/-- All irreducible constituents of one relative cuspidal induction have the
same supercuspidal support in each coarse block. -/
def RelativeCuspidalBlockSupportsStatement : Prop :=
  letI := T.topology
  letI := T.leviTopologicalGroup B
  ∀ (_ : 0 < n) {X : Type z} [AddCommGroup X] [Module ℂ X]
    (ξ : Representation ℂ ((B.flatten S).Levi E.Carrier) X),
    ξ.IsIrreducible → IsLeviCuspidal (B.flatten S) ξ →
    ∃ s : Fin B.length → Multiset (CuspidalDatum.{z,v} T),
      (∀ i, ((s i).map CuspidalDatum.rank).sum = B.size i) ∧
      ∀ (A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E.Carrier)),
        (∀ i, (A i).IsIrreducible) →
        IsSubquotient (Induction.smoothInduced (relParabolic E.Carrier B (B.flatten S))
          (ξ.comp (relProjection E.Carrier B (B.flatten S))))
          (FiniteTensor.external fun i => (A i).representation) →
        ∀ i, T.IsSupercuspidalSupport ((A i).universeLift.{v}) (s i)

set_option maxHeartbeats 1000000 in
theorem relativeCuspidalInduction_blockSupports : RelativeCuspidalBlockSupportsStatement.{v,z} T B S := by
  let := T.topology
  let := T.leviTopologicalGroup B
  intro hn X _ _ ξ hξ hc
  obtain ⟨C, ⟨e⟩⟩ := relativeCuspidalInductionBlockProducts T B S hn ξ hξ hc
  let s (i : Fin B.length) : Multiset (CuspidalDatum.{z,v} T) :=
    Multiset.ofList (List.ofFn fun j =>
      (⟨(S i).size j, (S i).positive j, (C i j).isoClass⟩ : CuspidalDatum.{z,v} T))
  refine ⟨s, fun i => ?_, fun A hA h => ?_⟩
  · change ((Multiset.ofList (List.ofFn _)).map CuspidalDatum.rank).sum = B.size i
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    exact (S i).sum_eq
  · exact normalizedBlockProducts_blockSupports T B S C A hA
      (IsSubquotient.of_equiv_left e.symm h)

end Langlands.BaseChange.TwistedLeviPaleyWiener
