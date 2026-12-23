import Langlands.Endoscopy.Rigid.Global.LocalExtensions
import Langlands.Endoscopy.Rigid.GerbeStatement
import Langlands.GaloisCohomology.Global.BrauerSequence.Statement

/-! # Canonical local extensions in the adelic condition

The adelic condition of Kaletha, *Global rigid inner forms*, Proposition 3.5.2,
using the minus-one local classes of *Rigid inner forms of real and p-adic groups*.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois GaloisCohomology ProfiniteCohomology ClassFieldTheory.Local

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- The invariant at each completion, with the arithmetic Frobenius convention. -/
def placeInvariant : (v : Place F) →
    cohomology (unitsModule (Completion v) (AlgebraicClosure (Completion v))) 2 →
      RationalModIntegers
  | .inl w => realInvariant w
  | .inr v => finiteInvariant v

theorem isLocalInvariant_placeInvariant (v : Place F) :
    IsLocalInvariant (Completion v) (AlgebraicClosure (Completion v)) (placeInvariant v) := by
  cases v with
  | inl w =>
    apply IsLocalInvariant.archimedean
    rcases w.isReal_or_isComplex with hr | hc
    · exact Or.inl ⟨InfinitePlace.Completion.ringEquivRealOfIsReal hr⟩
    · exact Or.inr ⟨InfinitePlace.Completion.ringEquivComplexOfIsComplex hc⟩
  | inr v =>
    exact IsLocalInvariant.nonarchimedean (F := v.adicCompletion F)
      (K := AlgebraicClosure (v.adicCompletion F)) (Langlands.Global.FiniteCompletion.valuativeRel v)
      (inferInstanceAs (TopologicalSpace (v.adicCompletion F)))
      (Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField v) inferInstance

namespace LocalExtensions

/-- Each extension realizes the canonical local class for the actual place invariant. -/
def IsCanonical (W : LocalExtensions F) : Prop := ∀ v, (W v).IsCanonical (placeInvariant v)

theorem exists_canonical (F : Type u) [Field F] [NumberField F]
    (hex : CanonicalExtensionExistenceStatement.{u}) : ∃ W : LocalExtensions F, IsCanonical W := by
  choose W hW using fun v : Place F => hex (Completion v) (AlgebraicClosure (Completion v))
    (placeInvariant v) (isLocalInvariant_placeInvariant v)
  exact ⟨W, hW⟩

theorem adelic_eq_of_canonical (hu : CanonicalExtensionUniquenessStatement.{u})
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (S : Tower F)
    {W W' : LocalExtensions F} (h : IsCanonical W) (h' : IsCanonical W') :
    adelic W ι S = adelic W' ι S := by
  apply adelic_congr
  intro v
  obtain ⟨e, he, _, hei, hep⟩ := hu _ _ _ (isLocalInvariant_placeInvariant v) _ _ (h v) (h' v)
  exact ⟨e, he, hei, hep⟩

end LocalExtensions

variable {ι : PlaceEmbeddings F (AlgebraicClosure F)} {S : Tower F} {ξ : BandH2 ι}

/-- Equality of the adelic image with the product of the Shapiro classes
from canonical local extensions, in the complex of adelic tori. -/
def BandH2.AdelicCondition (S : Tower F) (ξ : BandH2 ι) : Prop :=
  ∃ W : LocalExtensions F, LocalExtensions.IsCanonical W ∧ ξ.adelicImage S = W.adelic ι S

namespace BandH2.AdelicCondition

open LocalExtensions

theorem eq_adelic (h : ξ.AdelicCondition S) (hu : CanonicalExtensionUniquenessStatement.{u})
    {W : LocalExtensions F} (hW : IsCanonical W) : ξ.adelicImage S = W.adelic ι S := by
  obtain ⟨W', hW', h'⟩ := h
  exact h'.trans (adelic_eq_of_canonical hu ι S hW' hW)

theorem exists_localizingMap (h : ξ.AdelicCondition S)
    (hu : CanonicalExtensionUniquenessStatement.{u}) {E : PExtension ι} (hE : E.Represents ξ)
    (v : Place F) {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
    (hW : W.IsCanonical (placeInvariant v)) : Nonempty (LocalizingMap v E W) := by
  obtain ⟨V, hV, hξ⟩ := h
  obtain ⟨e, he, _, hei, hep⟩ := hu _ _ _ (isLocalInvariant_placeInvariant v) _ _ (hV v) hW
  obtain ⟨s, hs, hproj, hfac⟩ := LocalExtensions.represents V v
  refine ⟨AdelicShapiro.localizingMap (representatives V) v hξ hE
    ⟨e ∘ s, he.comp hs, fun σ => (hep _).trans (hproj σ), fun σ τ => ?_⟩⟩
  rw [← hei, hfac, map_mul, map_mul, map_inv]
  rfl

end BandH2.AdelicCondition

end Langlands.Endoscopy.Rigid.Global
