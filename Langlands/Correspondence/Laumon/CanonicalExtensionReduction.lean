import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CanonicalExtensionBaseChange
import Langlands.Correspondence.Laumon.ConstantCovers

/-!
# The properties of the canonical extension from the Katz–Gabber retraction theorem

`CanonicalExtensionMonodromyReductionStatement`: the Katz–Gabber retraction theorem
`KatzGabberRetractionStatement` and the preservation of speciality under finite extension of the
ground field `GmBaseChangeSpecialStatement` imply `CanonicalExtensionMonodromyStatement`; it is
proved by `canonicalExtensionMonodromy_of_retraction`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Langlands.Henniart.LocalNumerical

/-- **Speciality and finite extension of the ground field.** For a finite extension `k₁` of a
finite field `k` and an end `e`, the pullback along `gmBaseChange k k₁ : 𝔾_{m,k₁} → 𝔾_{m,k}` of a
lisse sheaf on which the special cover kernel relative to `e` acts trivially is a lisse sheaf on
which the special cover kernel over `k₁` relative to `e` acts trivially. -/
def GmBaseChangeSpecialStatement : Prop :=
  ∀ (k k₁ : Type u) [Field k] [Field k₁] [Finite k] [Finite k₁] [Algebra k k₁] (ℓ : ℕ)
    [Fact ℓ.Prime] (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k)),
    (∀ g ∈ coverKernel (gmEndPoint k e) (specialCover k e), ∀ v,
      gmMonodromy k ℓ e F g v = v) →
    ∀ g ∈ coverKernel (gmEndPoint k₁ e) (specialCover k₁ e), ∀ v,
      gmMonodromy k₁ ℓ e (F.upperStar ℓ (gmBaseChange k k₁)) g v = v

/-- The Katz–Gabber retraction theorem and the preservation of speciality under finite extension
of the ground field imply the properties of the canonical extension. -/
def CanonicalExtensionMonodromyReductionStatement : Prop :=
  KatzGabberRetractionStatement.{u} → GmBaseChangeSpecialStatement.{u} →
    CanonicalExtensionMonodromyStatement.{u}

/-- **The canonical extension** (Laumon, Théorème (2.2.2.2) and the paragraph after it, p. 157;
Katz 1986, Theorem (1.5.6) and Corollary (1.5.7), pp. 85–86), from the Katz–Gabber retraction
theorem and the preservation of speciality under finite extension of the ground field. -/
theorem canonicalExtensionMonodromy_of_retraction :
    CanonicalExtensionMonodromyReductionStatement.{u} := by
  intro hKG hBC k _ _ ℓ _ _ e r hr
  have hker : r.ker = coverKernel (gmEndPoint k e) (specialCover k e) := ((hKG k e).2.2 r hr).1
  refine ⟨fun V hV => ⟨?_, ?_, ?_, ?_, ?_⟩, fun V W hV hW f => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact canonicalExtension_localMonodromy k ℓ e r hr.1 hr.2.2.1 V hV
  · exact canonicalExtension_isTameLisseAt k ℓ e r hr.1 hr.2.1 V hV
  · exact canonicalExtension_special k ℓ e r hr.1 hker.ge V hV
  · exact fun F hF hFV => nonempty_iso_canonicalExtension k ℓ e r hr.1 hr.2.2.1 hker.le V hV F hF hFV
  · exact canonicalExtension_finite_geometric k ℓ e r hr.1 hr.2.2.2 V hV
  · exact canonicalExtensionStalkEquiv_gmStalkMap k ℓ e r hr.1 hV hW f
  · exact eq_canonicalExtensionMap k ℓ e r hr.1 hV hW f
  · exact fun V₁ V₂ V₃ h₁ h₂ h₃ f g hf hg hfg =>
      canonicalExtensionMap_shortExact k ℓ e r hr.1 h₁ h₂ h₃ f g hf hg hfg
  · exact canonicalExtension_tensor k ℓ e r hr.1
  · exact canonicalExtension_upperStar_gmStructure k ℓ e r hr.1 hr.2.2.1 hker.le
      (coverKernel_specialCover_le_gmGeometricSubgroup k e)
  · intro k₁ _ _ _
    refine ⟨exists_isEndGaloisBaseChange k k₁, fun j ι res hb r₁ hr₁ V hV => ?_⟩
    have hker₁ : r₁.ker = coverKernel (gmEndPoint k₁ e) (specialCover k₁ e) :=
      ((hKG k₁ e).2.2 r₁ hr₁).1
    exact canonicalExtension_upperStar_gmBaseChange hr.1 hr₁.1 hr.2.2.1 hr₁.2.2.1 hker₁.le hb V
      hV (hBC k k₁ ℓ e _ (canonicalExtension_special k ℓ e r hr.1 hker.ge V hV))

end Langlands.Henniart.Laumon
