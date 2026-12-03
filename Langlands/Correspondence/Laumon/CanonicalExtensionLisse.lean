import Langlands.Correspondence.Laumon.CanonicalExtensionProof
import Langlands.Correspondence.Laumon.FieldMonodromyLadicProof
import Langlands.Correspondence.Laumon.KatzGabberRetractionProof

/-!
# Extension of a lisse sheaf from a punctured end

The Katz–Gabber canonical extension of the field monodromy of a lisse sheaf on the
punctured henselian trait restricts to that sheaf and is tame at the opposite end.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- The Katz–Gabber extension of the monodromy of `V` realizes `V` as the restriction of a
lisse sheaf on `𝔾_m` tame at the opposite end. -/
theorem exists_lisse_upperStar_puncturedEndToGm
    (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar k)
    (e : FourierEnd) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k e)) :
    ∃ F : ProEtale.LisseSheaf ℓ (gmOpen k),
      Nonempty (F.upperStar ℓ (puncturedEndToGm k e) ≅ V) ∧ IsTameLisseAt k ℓ e.opposite F := by
  obtain ⟨r, hr, _⟩ := (katzGabberRetraction k e).2.1
  let M := fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)
  obtain ⟨hContinuous, hFull, hFaithful, _⟩ :=
    ladicFieldMonodromyStatement.{u, u + 1}.1 ℓ (endField k) (endGenericClosure k)
  let : M.Full := hFull
  let : M.Faithful := hFaithful
  let F := canonicalExtension k ℓ e r hr.1 (M.obj V) (hContinuous V).1
  obtain ⟨⟨a⟩, hTame, _⟩ :=
    (canonicalExtensionMonodromy k ℓ hℓ e r hr).1 (M.obj V) (hContinuous V).1
  exact ⟨F, ⟨M.preimageIso (FiniteRepresentation.isoOfEquiv a)⟩, hTame⟩

end Langlands.Henniart.Laumon
