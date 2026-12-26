import Langlands.Endoscopy.Classification.IdentityUnitaryProof
import Langlands.Endoscopy.Classification.FiniteConstituents
import Langlands.Representation.Character.FiniteExpansion
import Langlands.Representation.Category.SmoothCoproducts

/-! # Finite length from a sum of characters on identity-component tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open HarmonicAnalysis SmoothRep Character
open private existsSign from Langlands.Endoscopy.Classification.IdentityUnitaryProof
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe g r o b
variable (H : LocalGroup.{g}) {I : Type o} [Fintype I] {J : Type b} [Fintype J]

/-- An equality of unsigned character sums restricted to the identity
component. No finiteness beyond admissibility is required on the left. -/
def IdentityExpansion (A : I → SmoothRep.{0,g,r} ℂ H.X) (ha : ∀ i, (A i).IsAdmissible)
    (label : J → H.Irr.{g,r}) : Prop :=
  ∀ f : H.IdentityTest, (∑ i, distribution H.haar (A i).representation (ha i) f.val) =
    ∑ j, H.theta (label j) f.val

private def sumSplitting {n : ℕ} (A : Fin n → SmoothRep.{0,g,r} ℂ H.X) :
    Summands (directSum A).representation (fun i => (A i).representation) where
  inc i := hom (directSumι A i)
  proj i := hom (directSumπ A i)
  retract i y := DFinsupp.single_eq_same
  orthogonal i j h y := DFinsupp.single_eq_of_ne h
  total y := by
    let z : Π₀ i, A i := y
    change ∑ i, DFinsupp.single (β := fun i => A i) i (z i) = z
    rw [← DFinsupp.sum_of_support_subset (f := z) (g := DFinsupp.single)
      (Finset.subset_univ _) (fun i _ => DFinsupp.single_zero i), DFinsupp.sum_single]

private theorem family_length (A : I → SmoothRep.{0,g,r} ℂ H.X) (ha : ∀ i, (A i).IsAdmissible)
    (B : J → SmoothRep.{0,g,r} ℂ H.X) (hb : ∀ j, (B j).IsAdmissible)
    (hi : ∀ j, (B j).IsIrreducible)
    (he : ∀ f, ∑ i, distribution H.haar (A i).representation (ha i) f =
      ∑ j, distribution H.haar (B j).representation (hb j) f) : ∀ i, (A i).HasFiniteLength := by
  let e := (Fintype.equivFin I).symm
  let t := (Fintype.equivFin J).symm
  let X := fun i => A (e i)
  let S := H.sumSplitting X
  have adm : (directSum X).IsAdmissible := by
    refine ⟨(directSum X).isSmooth, fun K => ?_⟩
    have : ∀ i, FiniteDimensional ℂ (fixedVectors (X i).representation K.toSubgroup) :=
      fun i => (ha (e i)).2 K
    apply FiniteDimensional.of_injective (LinearMap.pi fun i => fixedVectorsMap (S.proj i) K.toSubgroup)
    intro x y h
    apply Subtype.ext
    rw [← S.total x.val, ← S.total y.val]
    exact Finset.sum_congr rfl fun i _ => congrArg (S.inc i) (congrArg Subtype.val (congrFun h i))
  have len : (directSum X).HasFiniteLength := by
    apply (finiteExpansion_iff H.haar adm).mp
    refine ⟨_,fun j => B (t j),fun j => hb (t j),fun j => hi (t j),?_⟩
    apply LinearMap.ext
    intro f
    rw [LinearMap.sum_apply]
    have h := Summands.trace_scalar H S adm (fun i => ha (e i)) LinearMap.id (fun _ => 1)
      (fun _ y => (one_smul ℂ _).symm) f
    simp only [one_mul] at h
    exact h.trans ((Equiv.sum_comp e (fun i => distribution H.haar (A i).representation (ha i) f)).trans
      ((he f).trans (Equiv.sum_comp t (fun j => distribution H.haar (B j).representation (hb j) f)).symm))
  intro i
  obtain ⟨k,rfl⟩ := e.surjective i
  exact IsFiniteLength.of_injective len
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (S.inc k))
    (Function.LeftInverse.injective (g := S.proj k) (S.retract k))

private def double (χ : H.X →* ℂˣ) (hχ : IsOpen (χ.ker : Set H.X))
    (A : I → SmoothRep.{0,g,r} ℂ H.X) : I ⊕ I → SmoothRep.{0,g,r} ℂ H.X :=
  Sum.elim A (fun i => (A i).twist χ hχ)

omit [Fintype I] in
private theorem double_adm (χ : H.X →* ℂˣ) (hχ : IsOpen (χ.ker : Set H.X))
    (A : I → SmoothRep.{0,g,r} ℂ H.X) (ha : ∀ i, (A i).IsAdmissible) :
    ∀ i, (H.double χ hχ A i).IsAdmissible := by
  rintro (i|i)
  · exact ha i
  exact (SmoothRep.isAdmissible_twist_iff χ hχ (A i)).mpr (ha i)

private theorem double_trace (χ : H.X →* ℂˣ) (hχ : IsOpen (χ.ker : Set H.X))
    (hl : IsLocallyConstant fun x => (χ x : ℂ)) (A : I → SmoothRep.{0,g,r} ℂ H.X)
    (ha : ∀ i, (A i).IsAdmissible) (f : SchwartzBruhat H.X) :
    ∑ i, distribution H.haar (H.double χ hχ A i).representation (H.double_adm χ hχ A ha i) f =
      ∑ i, distribution H.haar (A i).representation (ha i) (f + weightedTest χ hl f) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add]
  exact congrArg (fun v => distribution H.haar (A i).representation (ha i) f + v)
    (distribution_twist_weightedTest H.haar (A i).representation (ha i) χ hl
      (H.double_adm χ hχ A ha (.inr i)) f)

variable {H} {A : I → SmoothRep.{0,g,r} ℂ H.X} {ha : ∀ i, (A i).IsAdmissible}
    {label : J → H.Irr.{g,r}}

/-- Add the sign twist of every term and apply the finite expansion criterion
on the full group to the resulting direct sum. -/
theorem IdentityExpansion.length (h : H.IdentityExpansion A ha label)
    (hi : H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2) :
    ∀ i, (A i).HasFiniteLength := by
  obtain ⟨χ,hχ,hl,_,hn⟩ := existsSign H hi
  let B := fun j => H.model (label j)
  have hb : ∀ j, (B j).IsAdmissible := fun j => (label j).property
  have irr : ∀ j, (B j).IsIrreducible := fun j => (label j).val.exists_eq.choose_spec.1
  have hirr : ∀ j, (H.double χ hχ B j).IsIrreducible := by
    rintro (j|j)
    · exact irr j
    exact (SmoothRep.isIrreducible_twist_iff χ hχ (B j)).mpr (irr j)
  have len := H.family_length _ (H.double_adm χ hχ A ha) _ (H.double_adm χ hχ B hb) hirr
  refine fun i => len (fun f => ?_) (.inl i)
  rw [H.double_trace χ hχ hl A ha, H.double_trace χ hχ hl B hb]
  exact h ⟨f + weightedTest χ hl f, fun x hx => by
    change f x + (χ x : ℂ) * f x = 0
    rw [hn x hx, neg_one_mul, add_neg_cancel]⟩

/-- When the left-hand representations carry invariant positive forms,
every label on the right is unitarizable. -/
theorem IdentityExpansion.unitary (h : H.IdentityExpansion A ha label)
    (hi : H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2)
    (hu : ∀ i, IsUnitarizable (A i).representation) : ∀ j, H.Unitary (label j) := by
  apply H.unitary_of_sum_mem hi J label
  let d (i : I) := fun f : H.IdentityTest =>
    distribution H.haar (A i).representation (ha i) f.val
  have he : (fun f : H.IdentityTest => ∑ j, H.theta (label j) f.val) = ∑ i, d i := by
    funext f
    rw [Finset.sum_apply]
    exact (h f).symm
  rw [he]
  apply Submodule.sum_mem
  intro i _
  have : IsNoetherian (MonoidAlgebra ℂ H.X) (A i).representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (h.length hi i)).1
  obtain ⟨D, hD⟩ := H.constituents_of_unitary (A i).representation (ha i) inferInstance (hu i)
  let θ (j : Fin D.length) := fun f : H.IdentityTest => H.theta (D.label j) f.val
  have hd : d i = ∑ j, θ j := by
    funext f
    rw [Finset.sum_apply]
    exact hD.character (ha i) f.val
  rw [hd]
  obtain ⟨S⟩ := hD
  apply Submodule.sum_mem
  intro j _
  have hj := (hu i).of_injective (S.inc j)
    (Function.LeftInverse.injective (g := S.proj j) (S.retract j))
  exact Submodule.subset_span ⟨_, (D.label j).property,
    (D.label j).val.exists_eq.choose_spec.1, hj, rfl⟩

end Langlands.Endoscopy.Classification.LocalGroup
