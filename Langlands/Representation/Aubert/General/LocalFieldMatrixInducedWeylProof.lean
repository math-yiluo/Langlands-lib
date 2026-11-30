import Langlands.Representation.Aubert.General.LocalFieldMatrixInducedWeylStatement
import Langlands.Representation.Aubert.General.LocalFieldMatrixParabolicPreservationProof
import Langlands.Representation.Aubert.LocalFieldOrderedProductClass
import Langlands.AllField.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.Representation.CuspidalSupport.BlockPermutationTensor
import Langlands.Representation.CuspidalSupport.MinimalConjugatingCosetsProof
import Langlands.Representation.Aubert.GradedInductionCommutativityProof

/-! Induced classes are permutation invariant by the actual graded induction product. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.Aubert.General.RationalPointFamily.GL

open _root_.CategoryTheory
open GeneralLinear SmoothRep CuspidalSupport
open SmoothRep.FiniteLengthGrothendieckGroup
open LocalFieldGraded

universe u v

variable {F : Type u} [Field F] (T : LocalFieldData F)

private theorem inducedClass_eq_of_equiv {n : ℕ} (B : BlockShape n) :
    letI := T.topology
    ∀ (A B' : SmoothRep.{0, u, max (u + 1) v} ℂ (B.Levi F))
      (hA : ((T.normalizedParabolicInductionFunctor B).obj A).HasFiniteLength)
      (hB : ((T.normalizedParabolicInductionFunctor B).obj B').HasFiniteLength),
      A.representation.Equiv B'.representation →
      ofRepresentation ((T.normalizedParabolicInductionFunctor B).obj A) hA =
        ofRepresentation ((T.normalizedParabolicInductionFunctor B).obj B') hB := by
  let := T.topology
  intro A B' hA hB e
  exact ofRepresentation_eq_of_equiv hA hB (T.normalizedParabolicInducedEquiv B e)

private theorem ordered_classes_perm {n : ℕ} (hn : 0 < n) (B : BlockShape n)
    (e : Equiv.Perm (Fin B.length)) :
    letI := T.topology
    letI : TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier := T.topology
    ∀ (A : ∀ i, SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear (B.size i) F))
      (_hA : ∀ i, (A i).IsIrreducible)
      (hI : ((AllFieldBZ.LocalFieldPackage.TopologicalData.normalizedProductInductionFunctor
        (F := AllFieldBZ.LocalFieldPackage.ofField F) T B).obj A).HasFiniteLength)
      (hJ : ((AllFieldBZ.LocalFieldPackage.TopologicalData.normalizedProductInductionFunctor
        (F := AllFieldBZ.LocalFieldPackage.ofField F) T (B.permute e)).obj
          (fun i => A (e i))).HasFiniteLength),
      ofRepresentation ((AllFieldBZ.LocalFieldPackage.TopologicalData.normalizedProductInductionFunctor
        (F := AllFieldBZ.LocalFieldPackage.ofField F) T B).obj A) hI =
      ofRepresentation ((AllFieldBZ.LocalFieldPackage.TopologicalData.normalizedProductInductionFunctor
        (F := AllFieldBZ.LocalFieldPackage.ofField F) T (B.permute e)).obj (fun i => A (e i))) hJ := by
  let := T.topology
  intro A hA hI hJ
  let K := AllFieldBZ.LocalFieldPackage.ofField F
  let : TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier := T.topology
  let : TopologicalSpace K.Carrier := T.topology
  let := inductionRing.{u, max (u + 1) v} (K := K) T
  let Z := fun (i : Fin B.length) =>
    LocalFieldGraded.inclusion.{u, max (u + 1) v} (K := K) T (B.size i)
      (ofRepresentation (A i) (hasFiniteLength_of_isIrreducible (hA i)))
  have h₁ := orderedProduct_class.{u, max (u + 1) v} (K := K) T hn B A hA hI
  have h₂ := orderedProduct_class.{u, max (u + 1) v} (K := K) T hn (B.permute e)
    (fun i => A (e i)) (fun i => hA (e i)) hJ
  have hprod : (∏ i, Z i) = ∏ i, Z (e i) := (Equiv.prod_comp e Z).symm
  have h := h₁.trans (hprod.trans h₂.symm)
  have h' := congrArg (DirectSum.component ℤ ℕ
    (fun r => GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} r K.Carrier) n) h
  simpa only [LocalFieldGraded.inclusion, DirectSum.component.lof_self] using h'

private theorem irreducible_classes {n : ℕ} (hn : 0 < n) (B C : BlockShape n)
    (w : Equiv.Perm (Fin n)) (hw : ConjugatesLevi (F := F) B C w) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (σ : SmoothRep.{0, u, max (u + 1) v} ℂ (B.Levi F)) (_hσ : σ.IsIrreducible)
      (hI : ((T.normalizedParabolicInductionFunctor B).obj σ).HasFiniteLength)
      (hJ : ((T.normalizedParabolicInductionFunctor C).obj
        ((transportFunctor B C w hw).obj σ)).HasFiniteLength),
      ofRepresentation ((T.normalizedParabolicInductionFunctor B).obj σ) hI =
        ofRepresentation ((T.normalizedParabolicInductionFunctor C).obj
          ((transportFunctor B C w hw).obj σ)) hJ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro σ hσ hI hJ
  let : TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier := T.topology
  let τ := (transportFunctor B C w hw).obj σ
  obtain ⟨⟨⟨p, hpmin⟩, hp⟩, ⟨⟨b, hb⟩, hwpb⟩, -⟩ := minimalConjugatingCosets w hw
  have hbB : ConjugatesLevi (F := F) B B b :=
    conjugatesLevi_of_blockIndex b (fun i => (i : ℕ)) Fin.val_injective
      (fun a => by rw [hb a])
  obtain ⟨e, he⟩ := exists_blockMap_of_conjugatesLevi hp
  have hτ : (transport B C p hp σ.representation).Equiv τ.representation := by
    refine (transportEquiv p hp (transportWeylEquiv b hb hbB σ.representation).symm).trans ?_
    rw [transport_transport hbB hp hw hwpb.symm]
    exact Representation.Equiv.refl _
  obtain ⟨rfl, rfl⟩ := eq_blockPermutation_of_blockIndex B e p hp hpmin he
  have ha := AllField.CuspidalSupport.irreducibleLeviAdmissibility T n B σ hσ
  obtain ⟨A, hA, _, ⟨Eσ⟩⟩ := AllField.CuspidalSupport.padicLeviAdmissibleFactorization F T n hn B σ hσ ha
  let Eτ : τ.representation.Equiv ((B.permute e).blockTensor (fun i => (A (e i)).representation)) :=
    hτ.symm.trans ((transportEquiv (B.blockPermutation e) hp Eσ).trans
      (blockPermutationTensorEquiv B e hp (fun i => (A i).representation)))
  let P := AllFieldBZ.LocalFieldPackage.TopologicalData.normalizedProductInductionFunctor
    (F := AllFieldBZ.LocalFieldPackage.ofField F) T B
  let Q := AllFieldBZ.LocalFieldPackage.TopologicalData.normalizedProductInductionFunctor
    (F := AllFieldBZ.LocalFieldPackage.ofField F) T (B.permute e)
  let I := (T.normalizedParabolicInductionFunctor B).obj σ
  let J := (T.normalizedParabolicInductionFunctor (B.permute e)).obj τ
  let eI : I.representation.Equiv (P.obj A).representation := T.normalizedParabolicInducedEquiv B Eσ
  let eJ : J.representation.Equiv (Q.obj (fun i => A (e i))).representation :=
    T.normalizedParabolicInducedEquiv (B.permute e) Eτ
  have hP : (P.obj A).HasFiniteLength := FiniteLengthAssembly.finiteLength_of_injective
    eI.symm.toIntertwiningMap eI.symm.injective hI
  have hQ : (Q.obj (fun i => A (e i))).HasFiniteLength := FiniteLengthAssembly.finiteLength_of_injective
    eJ.symm.toIntertwiningMap eJ.symm.injective hJ
  exact (ofRepresentation_eq_of_equiv hI hP eI).trans
    ((ordered_classes_perm T hn B e A hA hP hQ).trans (ofRepresentation_eq_of_equiv hJ hQ eJ).symm)

/-- Actual normalized induction on exact finite-length classes is invariant
under Weyl conjugation of the inducing Levi representation. -/
theorem localFieldMatrixInducedWeyl : LocalFieldMatrixInducedWeylStatement.{u, v} := by
  intro F _ T n B C w hw
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro σ hσ
  let h := localFieldMatrixParabolicPreservation.{u, v} F T n
  let A := (transportFunctor B C w hw).obj σ
  have hA := transportFunctor_preservesFiniteLength F B C w hw σ hσ
  have hI := (h B).1 σ hσ
  have hJ := (h C).1 A hA
  refine ⟨hI, hJ, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hB : B.length = 0 := Nat.eq_zero_of_le_zero B.length_le
    have hC : C.length = 0 := Nat.eq_zero_of_le_zero C.length_le
    have hCB : C = B := BlockShape.ext_of_size (hC.trans hB.symm)
      (fun i => absurd i.isLt (by simp [hC]))
    subst C
    have hwB : w ∈ Geometric.blockWeyl B := fun i => Fin.elim0 i
    exact inducedClass_eq_of_equiv T B σ A hI hJ (transportWeylEquiv w hwB hw σ.representation).symm
  let l := map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1
  let r := map (T.normalizedParabolicInductionFunctor C) (h C).1 (h C).2.1
  let tr := map (transportFunctor B C w hw) (transportFunctor_preservesFiniteLength F B C w hw)
    (transportFunctor_preservesShortExact F B C w hw)
  have he : l = r.comp tr := by
    apply Langlands.Aubert.hom_ext_irreducible ℂ (B.Levi F)
    intro D hD
    dsimp only [l, r, tr, LinearMap.comp_apply]
    rw [map_ofRepresentation, map_ofRepresentation, map_ofRepresentation]
    exact irreducible_classes T hn B C w hw D hD _ _
  have h' := LinearMap.congr_fun he (ofRepresentation σ hσ)
  dsimp only [l, r, tr, LinearMap.comp_apply] at h'
  rwa [map_ofRepresentation, map_ofRepresentation, map_ofRepresentation] at h'

end Langlands.Aubert.General.RationalPointFamily.GL
