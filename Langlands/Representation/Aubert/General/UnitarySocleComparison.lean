import Langlands.Representation.Classification.ArtinianSocleEmbedding
import Langlands.Representation.Classification.BernsteinShiftedHighestDerivativeUnitarityProof
import Langlands.Representation.Aubert.General.RationalSameLeviGenericIsoFromIrreducibilityProof
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof

/-! # The obstruction from a unitary subrepresentation and two Jacquet quotients -/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General

open Classification SmoothRep

universe uG uM uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [Group M] [TopologicalSpace M]

/-- Suppose a nonzero admissible unitarizable `A` embeds in a finite-length
representation with an irreducible socle. If `A` maps nontrivially into a
second representation whose socle has irreducible Jacquet module, then the
Jacquet module of `A` cannot have two distinct irreducible quotients. -/
theorem false_of_unitary_subrepresentation_two_distinct_Jacquet_quotients
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uM, uV} ℂ M)
    (hcof : CompactOpenCofinal G) {A X Y S T : SmoothRep.{0, uG, uV} ℂ G}
    [Nontrivial A] (hA : A.IsAdmissible) (hunitary : IsUnitarizable A.representation)
    (hX : X.HasFiniteLength) (hsocX : IsIrreducibleSocle X.representation S.representation)
    (hsocY : IsIrreducibleSocle Y.representation T.representation)
    (hTJ : (J.obj T).IsIrreducible)
    (i : A ⟶ X) (hi : Function.Injective (hom i)) (f : A ⟶ Y) (hf : hom f ≠ 0)
    {σ τ : SmoothRep.{0, uM, uV} ℂ M} (hσ : σ.IsIrreducible) (hτ : τ.IsIrreducible)
    (hne : ¬ Nonempty (σ ≅ τ))
    (qσ : J.obj A ⟶ σ) (qτ : J.obj A ⟶ τ) (hqσ : qσ ≠ 0) (hqτ : qτ ≠ 0) : False := by
  have hAfin := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective i hi hX
  let : A.representation.IsIrreducible :=
    ShiftedHighestDerivative.isIrreducible_of_complemented_of_isIrreducibleSocle hAfin
      (admissibleUnitarySemisimplicity G hcof A A.representation hA hunitary) hsocX i hi
  have hfi := (Representation.IsIrreducible.injective_or_eq_zero (hom f)).resolve_right hf
  let e := socleEquivOfInjective (hom f) hfi (hsocY.socle_eq _ inferInstance (hom f) hfi)
  obtain ⟨eT⟩ := hsocY.nonempty_socleEquiv
  have hAJ : (J.obj A).IsIrreducible :=
    isIrreducible_of_iso (J.mapIso (mkIso (eT.trans e.symm))) hTJ
  obtain ⟨eσ⟩ := nonempty_iso_of_isIrreducible_of_ne_zero hAJ hσ qσ hqσ
  obtain ⟨eτ⟩ := nonempty_iso_of_isIrreducible_of_ne_zero hAJ hτ qτ hqτ
  exact hne ⟨eσ.symm ≪≫ eτ⟩

end Langlands.Aubert.General
