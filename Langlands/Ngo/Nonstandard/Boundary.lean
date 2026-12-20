import Langlands.Geometry.Perverse.FiniteLength
import Langlands.Geometry.Perverse.PureConstituents
import Langlands.Geometry.Perverse.IntermediateExtensionProof

/-! # Descent of the absence of boundary constituents -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

variable {C D : Type*} [Category* C] [Category* D]

/-- No nonzero quotient of a subobject of `K` vanishes on restriction. -/
def NoBoundarySubquotients (J : C ⥤ D) (K : C) : Prop :=
  ∀ ⦃A B : C⦄ (i : A ⟶ K) (p : A ⟶ B), Mono i → Epi p → IsZero (J.obj B) → IsZero B

section Descent

variable {ι : Type*} {E : ι → Type*} {F : ι → Type*}
  [∀ i, Category* (E i)] [∀ i, Category* (F i)]
  {J : C ⥤ D} {K : C}

/-- Test the boundary after pullback to a family detecting zero objects.
Only one direction of compatibility with open restriction is needed. -/
theorem NoBoundarySubquotients.descend (P : ∀ i, C ⥤ E i) (R : ∀ i, E i ⥤ F i)
    [∀ i, (P i).PreservesMonomorphisms] [∀ i, (P i).PreservesEpimorphisms]
    (detect : ∀ B, (∀ i, IsZero ((P i).obj B)) → IsZero B)
    (compat : ∀ B, IsZero (J.obj B) → ∀ i, IsZero ((R i).obj ((P i).obj B)))
    (h : ∀ i, NoBoundarySubquotients (R i) ((P i).obj K)) : NoBoundarySubquotients J K := by
  intro A B a b ha hb hz
  exact detect B fun i => h i ((P i).map a) ((P i).map b) inferInstance inferInstance
    (compat B hz i)

end Descent

section Length

variable [Abelian C] [Abelian D] {J : C ⥤ D} {K L : C}

theorem simple_quotient_of_length (len : LengthInduction C) (K : C) (hne : ¬ IsZero K) :
    ∃ (S : C) (p : K ⟶ S), Epi p ∧ Simple S := by
  let Q := fun A : C => ¬ IsZero A → ∃ (S : C) (p : A ⟶ S), Epi p ∧ Simple S
  suffices ∀ A, Q A from this K hne
  apply len Q
  · exact fun _ hz hn => False.elim (hn hz)
  · exact fun A hs _ => ⟨A, 𝟙 A, inferInstance, hs⟩
  · intro A B e h hn
    obtain ⟨S, p, _, hs⟩ := h (fun hz => hn (hz.of_iso e.symm))
    exact ⟨S, e.inv ≫ p, inferInstance, hs⟩
  · intro T ht h₁ h₃ hn
    by_cases hz : IsZero T.X₃
    · have : IsIso T.f := ht.isIso_f_iff.mpr hz
      obtain ⟨S, p, _, hs⟩ := h₁ (fun h => hn (h.of_iso (asIso T.f).symm))
      exact ⟨S, inv T.f ≫ p, inferInstance, hs⟩
    · have := ht.epi_g
      obtain ⟨S, p, _, hs⟩ := h₃ hz
      exact ⟨S, T.g ≫ p, inferInstance, hs⟩

theorem noBoundarySubquotients_of_simple [J.PreservesEpimorphisms] (len : LengthInduction C)
    (h : OnSimpleSubquotients (fun S => ¬ IsZero (J.obj S)) K) :
    NoBoundarySubquotients J K := by
  intro A B i p hi hp hz
  by_contra hn
  obtain ⟨S, q, _, hs⟩ := simple_quotient_of_length len B hn
  exact h A S i (p ≫ q) hi inferInstance hs (hz.of_epi (J.map q))

variable [J.PreservesEpimorphisms] [J.PreservesMonomorphisms]

theorem NoBoundarySubquotients.noBoundary (h : NoBoundarySubquotients J K) : NoBoundary J K := by
  intro Z hz
  constructor
  · intro f
    have h0 := h (image.ι f) (𝟙 _) inferInstance inferInstance (hz.of_epi (J.map (factorThruImage f)))
    rw [← image.fac f, h0.eq_of_src (image.ι f) 0, comp_zero]
  · intro f
    have h0 := h (𝟙 _) (factorThruImage f) inferInstance inferInstance (hz.of_mono (J.map (image.ι f)))
    rw [← image.fac f, h0.eq_of_tgt (factorThruImage f) 0, zero_comp]

/-- An isomorphism on the open gives an isomorphism on the whole space. -/
theorem iso_of_restriction {I : D ⥤ C} (hI : IsIntermediateExtension J I)
    (hK : NoBoundarySubquotients J K) (hL : NoBoundarySubquotients J L)
    (e : J.obj K ≅ J.obj L) : Nonempty (K ≅ L) := by
  obtain ⟨i⟩ := hI.2.2.2.2.1 K hK.noBoundary
  obtain ⟨j⟩ := hI.2.2.2.2.1 L hL.noBoundary
  exact ⟨i ≪≫ I.mapIso e ≪≫ j.symm⟩

end Length

end Langlands.Ngo.Nonstandard
