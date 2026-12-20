import Langlands.Endoscopy.Real.ProductCMDiscriminant
import Langlands.Endoscopy.Real.ProductQuadraticSymbol

/-! # The Artin character of the product discriminant -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global ClassFieldTheory.Global.Artin
open NumberField (IsTotallyReal)

universe u v w
variable {K : Type u} [Field K] [NumberField K] {s : Shape}

namespace AuxiliaryField

variable [IsTotallyReal K] (L : AuxiliaryField K)

theorem fixes_radical_iff (σ : L.E ≃ₐ[K] L.E) :
    σ L.radical.b = L.radical.b ↔ σ = 1 := by
  refine ⟨fun h => ?_, fun e => e ▸ rfl⟩
  let : Fintype (L.E ≃ₐ[K] L.E) := Fintype.ofFinite _
  have hσ := Finset.mem_univ σ
  rw [aut_pair, Finset.mem_insert, Finset.mem_singleton] at hσ
  refine hσ.resolve_right fun he => ?_
  rw [he] at h
  have hr : CMHalfWeight.conjugationRatio L.radical.b = 1 :=
    div_eq_one.mpr (Units.ext h.symm)
  rw [L.radical.anti] at hr
  have hn : (-1 : L.E) = 1 := congrArg Units.val hr
  norm_num at hn

theorem determinant_eq_character : L.determinant = quadraticCharacter L.radical.a := by
  let : IsAbelianGalois K L.E := IsAbelianGalois.of_isCyclic K L.E
  apply ContinuousMonoidHom.ext
  intro x
  apply Units.ext
  rw [determinant_apply, quadraticCharacter_apply, quadraticSymbol_artin x L.radical.square]
  exact if_congr (L.fixes_radical_iff _).symm rfl rfl

end AuxiliaryField

namespace Family

variable (F : Family K (Negative s))

/-- The representative of the discriminant square class of a subcollection of rows. -/
def partialDiscriminant (J : Finset s.I) : Kˣ := ∏ i ∈ J, F.rowRad i

variable [IsTotallyReal K]

theorem rowDet_eq_character (i : s.I) : F.rowDet i = quadraticCharacter (F.rowRad i) := by
  unfold rowDet rowRad
  split
  · exact ((quadraticCharacter_eq_one_iff _).mpr ⟨1, (one_mul _).symm⟩).symm
  · exact AuxiliaryField.determinant_eq_character _

theorem partial_character (J : Finset s.I) (x : IdeleClasses K) :
    quadraticCharacter (F.partialDiscriminant J) x = ∏ i ∈ J, F.rowDet i x := by
  rw [quadraticCharacter_apply, partialDiscriminant, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [F.rowDet_eq_character]; rfl

theorem productDet_eq_character : F.productDet = quadraticCharacter F.discriminant := by
  apply ContinuousMonoidHom.ext
  intro x
  rw [productDet_apply]
  exact (F.partial_character Finset.univ x).symm

theorem partial_unramified (J : Finset s.I) (v : FinitePlace K) :
    Unramified ((quadraticCharacter (F.partialDiscriminant J)).finiteComponent v) ↔
    ∀ i : Negative s, i.1 ∈ J → v ∉ (F.ext i).ramified := by
  constructor
  · intro hu i hi hv
    have hr := (F.rowDet_ramified v i.1).mpr ⟨i, rfl, hv⟩
    apply hr
    intro a
    specialize hu a
    change quadraticCharacter (F.partialDiscriminant J) (finiteClassInclusion K v
      (Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom a)) = 1 at hu
    rw [partial_character, Finset.prod_eq_single_of_mem i.1 hi] at hu
    · exact hu
    · intro j _ hj
      have huj : Unramified ((F.rowDet j).finiteComponent v) :=
        by_contradiction fun h => hj (F.rowDet_sparse v h hr)
      exact huj a
  · intro h a
    change quadraticCharacter (F.partialDiscriminant J) (finiteClassInclusion K v
      (Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom a)) = 1
    rw [partial_character]
    refine Finset.prod_eq_one fun i hi => ?_
    have hui : Unramified ((F.rowDet i).finiteComponent v) := by
      by_contra hn
      obtain ⟨j, rfl, hj⟩ := (F.rowDet_ramified v i).mp hn
      exact h j hi hj
    exact hui a

theorem partial_detect (J : Finset s.I) (i : Negative s) :
    ¬ Unramified ((quadraticCharacter (F.partialDiscriminant J)).finiteComponent (F.ext i).p) ↔
      i.1 ∈ J := by
  rw [F.partial_unramified]
  refine ⟨fun h => by_contradiction fun hi => h ?_, fun hi h => h i hi (F.ext i).p_mem⟩
  intro j hj hp
  have he := F.sparse _ (F.ext i).p_mem hp
  exact hi (he.symm ▸ hj)

omit [IsTotallyReal K] in
private theorem partial_inter (J J' : Finset s.I)
    (h : ∀ i : Negative s, i.1 ∈ J → i.1 ∈ J') :
    F.partialDiscriminant (J ∩ J') = F.partialDiscriminant J := by
  apply Finset.prod_subset Finset.inter_subset_left
  intro i hi hn
  have he : (s.kind i).detSign = 1 := by_contradiction fun hc =>
    hn (Finset.mem_inter.mpr ⟨hi, h ⟨i, hc⟩ hi⟩)
  exact dite_eq_left he

theorem partial_eq_iff (J J' : Finset s.I) :
    IsSquare ((F.partialDiscriminant J / F.partialDiscriminant J' : Kˣ) : K) ↔
      ∀ i : Negative s, i.1 ∈ J ↔ i.1 ∈ J' := by
  rw [← quadraticCharacter_eq_iff]
  constructor
  · intro h i
    rw [← F.partial_detect J i, ← F.partial_detect J' i, h]
  · intro h
    rw [← F.partial_inter J J' (fun i => (h i).mp), ← F.partial_inter J' J (fun i => (h i).mpr),
      Finset.inter_comm]

theorem coordinates_character {v : FinitePlace K}
    {χ : ∀ i : Orthogonal s, HeckeCharacter (F.planes.ext i).E}
    (P : ∀ i, (F.planes.ext i).LocalPair v (χ i)) (a : Symplectic s → ℂˣ)
    (x : (FiniteCompletion K v)ˣ) :
    ∏ i, ∏ j, F.coordinates P a i j x = (quadraticCharacter F.discriminant).finiteComponent v x := by
  rw [← F.productDet_eq_character]
  change _ = F.productDet (finiteClassInclusion K v x)
  rw [productDet_apply]
  exact Finset.prod_congr rfl fun i _ => (F.coordinates_spec P a i).1 x

end Family
end Langlands.Endoscopy.Real.ProductGlobalization.CM
