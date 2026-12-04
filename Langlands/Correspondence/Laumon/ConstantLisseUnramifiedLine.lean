import Langlands.Correspondence.Laumon.CanonicalExtensionBaseChange
import Langlands.Correspondence.Laumon.CompletedUnramifiedLine
import Langlands.Correspondence.Laumon.CompletionConstants
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.EndConstantsGalois
import Langlands.Correspondence.Laumon.FieldMonodromyLadic
import Langlands.Correspondence.Laumon.TameLisseLineDecomposition
import Langlands.Correspondence.Laumon.UnramifiedLinesProof

/-!
# Lisse lines on the constants and unramified characters of the completed end

The scalar character of a lisse line on the constants pulls back to an unramified
character of the completed end. The line constructed from this character has the
same monodromy on the constants.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open Langlands.Henniart.LocalNumerical
open Langlands.LocalGalois.SepClosed (absoluteInertia)

namespace Langlands.Henniart.Laumon

attribute [local instance] endConstantsAlgebra isSepClosure_endConstants
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Scalar

variable (ℓ : ℕ) [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

set_option hygiene false in
local notation "E" => PadicAlgCl ℓ

/-- The scalar character of a continuous rank-one representation whose matrix entries lie in a
finite extension of `ℚ_ℓ` is continuous and takes its values in that extension. -/
theorem exists_scalarCharacter_finiteValues (A : FiniteRepresentation.{0, u, v} E G)
    (hA : IsLadicContinuous ℓ A) (hdef : IsLadicDefinedOverFiniteExtension ℓ A)
    (hr : Module.finrank E A = 1) :
    ∃ δ : G →* Eˣ, Continuous δ ∧ (∀ g v, A.representation g v = (δ g : E) • v) ∧
      ∃ L : IntermediateField ℚ_[ℓ] E, FiniteDimensional ℚ_[ℓ] L ∧ ∀ g, (δ g : E) ∈ L :=
  Exists.elim (exists_continuous_scalarCharacter ℓ A hA hr) fun δ hδ =>
    Exists.elim hdef fun L hL => Exists.elim hL.2 fun b hb =>
      let i : Fin (Module.finrank E A) := ⟨0, hr.symm ▸ Nat.zero_lt_one⟩
      have he (g : G) : b.repr (A.representation g (b i)) i = (δ g : E) := by
        rw [hδ.2, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      ⟨δ, hδ.1, hδ.2, L, hL.1, fun g => he g ▸ hb g i i⟩

end Scalar

section Transfer

variable {K G G' H : Type*} [Field K] [Monoid G] [Monoid G'] [Monoid H]

/-- Let `A` be a representation of `G` and `B` a representation of `G'` equivalent to the
restriction of `A` along `q : G' → G`. If `B` acts through a scalar `χ h` at the image of `h`
under `p : H → G'`, with `χ h = δ (q (p h))`, and `q ∘ p` is surjective, then `A` acts through
the scalar `δ g` at every `g`. -/
theorem representation_eq_smul_of_equiv_restrict {A : FiniteRepresentation K G}
    {B : FiniteRepresentation K G'} (q : G' →* G) (p : H →* G')
    (hs : ∀ g, ∃ h, q (p h) = g) (b : FiniteRepresentation.Equiv (A.restrict q) B)
    (χ : H → K) (δ : G → K) (hB : ∀ h w, B.representation (p h) w = χ h • w)
    (hχ : ∀ h, χ h = δ (q (p h))) (g : G) (v : A) :
    A.representation g v = δ g • v := by
  obtain ⟨h, rfl⟩ := hs g
  let w : FiniteRepresentation.restrict q A := v
  have h1 : b.toLinearEquiv ((FiniteRepresentation.restrict q A).representation (p h) w) =
      B.representation (p h) (b.toLinearEquiv w) :=
    LinearMap.congr_fun (b.isIntertwining' (p h)) w
  have h2 : b.toLinearEquiv (δ (q (p h)) • w) = δ (q (p h)) • b.toLinearEquiv w :=
    b.toLinearEquiv.map_smul _ _
  exact b.toLinearEquiv.injective
    (h1.trans ((hB h _).trans ((congrArg (· • b.toLinearEquiv w) (hχ h)).trans h2.symm)))

end Transfer

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ
local notation "X" => LaurentSeries k
local notation "ΩX" => SeparableClosure X
local notation "C" => endConstants k

/-- The field monodromy of the unramified line of `χ` on the constants, restricted along the
constants of the end, is the field monodromy of its pullback to the end at `0`. -/
def unramifiedLineConstantsEquiv (χ : ladicUnramifiedCharacters X ΩX ℓ) :
    FiniteRepresentation.Equiv
      ((fieldMonodromyRepresentation ℓ k C (unramifiedLine k ℓ χ)).restrict (constantsGalois k))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        ((unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero))) :=
  fieldMonodromyEquivRestrict ℓ ((endRing k).subtype.comp (endConstantHom k))
    (endConstants k).subtype (fun _ => rfl) (constantsGalois k) (fun _ _ => rfl)
    (unramifiedLine k ℓ χ)

/-- The unramified line of `χ` has rank one on the constants. -/
theorem finrank_unramifiedLine_constants (χ : ladicUnramifiedCharacters X ΩX ℓ) :
    Module.finrank E (fieldMonodromyRepresentation ℓ k C (unramifiedLine k ℓ χ)) = 1 :=
  (unramifiedLineConstantsEquiv k ℓ χ).toLinearEquiv.finrank_eq.trans
    ((rank_endCompletionLisseFunctor_obj k ℓ
      ((unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero))).symm.trans
      (completedUnramifiedLine_rank_monodromy k ℓ χ .zero).1)

/-- Every element of the Galois group of the constants is the image of an element of the
absolute Galois group of `LaurentSeries k`. -/
theorem exists_constantsGalois_completionRestriction_eq (g : Gal(C/k)) :
    ∃ σ : Gal(ΩX/X), constantsGalois k (completionRestriction k σ) = g :=
  Exists.elim (constantsGalois_surjective g) fun g' hg' =>
    Exists.elim ((henselianCompletionGalois k).bijective.surjective g') fun σ hσ =>
      ⟨σ, (congrArg (constantsGalois k) hσ).trans hg'⟩

/-- The Galois group of the constants acts on the unramified line of `χ` through `δ` when `χ`
is `δ` composed with restriction to the constants. The line has rank one. -/
theorem unramifiedLine_constants_monodromy (χ : ladicUnramifiedCharacters X ΩX ℓ)
    (δ : Gal(C/k) →* Eˣ)
    (hχ : ∀ σ, χ.1 σ = δ (constantsGalois k (completionRestriction k σ))) :
    Module.finrank E (fieldMonodromyRepresentation ℓ k C (unramifiedLine k ℓ χ)) = 1 ∧
      ∀ g v, fieldMonodromy ℓ k C (unramifiedLine k ℓ χ) g v = (δ g : E) • v :=
  ⟨finrank_unramifiedLine_constants k ℓ χ,
    representation_eq_smul_of_equiv_restrict (constantsGalois k) (completionRestriction k)
      (exists_constantsGalois_completionRestriction_eq k) (unramifiedLineConstantsEquiv k ℓ χ)
      (fun σ => (χ.1 σ : E)) (fun g => (δ g : E)) ((unramifiedLineMonodromy k ℓ χ).2.1 .zero)
      (fun σ => congrArg Units.val (hχ σ))⟩

/-- A rank-one lisse sheaf on the constants is isomorphic to an `unramifiedLine` for a
character of the completed end. -/
theorem exists_unramifiedLine_iso_of_constant_rank_one
    (U : ProEtale.LisseSheaf ℓ (Spec (CommRingCat.of k)))
    (hU : Module.finrank E (fieldMonodromyRepresentation ℓ k C U) = 1) :
    ∃ χ : ladicUnramifiedCharacters X ΩX ℓ, Nonempty (U ≅ unramifiedLine k ℓ χ) := by
  have hhome := fieldGaloisToAut_isHomeomorph k C
  obtain ⟨δ, hδ, hδU, L, hL, hδL⟩ := exists_scalarCharacter_finiteValues ℓ
    (fieldMonodromyRepresentation ℓ k C U)
    (isLadicContinuous_fieldMonodromyRepresentation ℓ hhome.continuous U)
    (isLadicDefinedOverFiniteExtension_fieldMonodromyRepresentation ℓ hhome U) hU
  let p := (constantsGalois k).comp (completionRestriction k)
  have hp : Continuous p :=
    (continuous_constantsGalois (k := k)).comp (henselianCompletionGalois k).continuous
  have hpI (σ : absoluteInertia X ΩX) : p σ = 1 :=
    AlgEquiv.ext fun a => Subtype.ext ((mem_absoluteInertia_iff k σ).mp σ.property a)
  let χ : ladicUnramifiedCharacters X ΩX ℓ :=
    ⟨⟨δ.comp p, hδ.comp hp⟩, fun σ => (congrArg δ (hpI σ)).trans (map_one δ),
      L, hL, fun σ => hδL (p σ)⟩
  have hV := unramifiedLine_constants_monodromy k ℓ χ δ fun _ => rfl
  exact ⟨χ, exists_lisseIso_of_rank_scalar ℓ hhome.surjective (hU.trans hV.1.symm)
    (fun g => (δ g : E)) hδU hV.2⟩

/-- Every lisse line over the finite constants is realized by an unramified character of the
completed end. -/
def ConstantLisseUnramifiedLineStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (U : ProEtale.LisseSheaf ℓ (Spec (.of k))),
    Module.finrank (PadicAlgCl ℓ) (fieldMonodromyRepresentation ℓ k (endConstants k) U) = 1 →
    ∃ χ : ladicUnramifiedCharacters (LaurentSeries k) (SeparableClosure (LaurentSeries k)) ℓ,
      Nonempty (U ≅ unramifiedLine k ℓ χ)

theorem constantLisseUnramifiedLine : ConstantLisseUnramifiedLineStatement.{u} :=
  fun k _ _ ℓ _ => exists_unramifiedLine_iso_of_constant_rank_one k ℓ

end Langlands.Henniart.Laumon
