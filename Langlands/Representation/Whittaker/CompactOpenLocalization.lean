import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Induction.CompactCoinvariantBijectivityProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.CompactOpenCoverUnimodularityProof

/-! # Character localization of compact induction in groups with compact open subgroups

For a Hausdorff locally compact group `G` whose compact open subgroups form a neighbourhood
basis of the identity and cover `G`, let `σ` be a smooth complex representation of a closed
subgroup `H` and `θ` a smooth character of `G`. The `(G, θ)`-coinvariants of the compact
induction `c-ind_H^G σ` are linearly isomorphic to the `(H, θ|_H)`-coinvariants of `σ`.
-/

noncomputable section

namespace Langlands.Whittaker

open MeasureTheory MeasureTheory.Measure

universe uG uV uW

variable {G : Type uG} [Group G]
variable {V : Type uV} {W : Type uW}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem coinvariantKer_top (ρ : Representation ℂ G V) :
    Representation.Coinvariants.ker (ρ.comp (⊤ : Subgroup G).subtype) =
      Representation.Coinvariants.ker ρ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, v⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker (ρ := ρ) g.val v
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, v⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker
      (ρ := ρ.comp (⊤ : Subgroup G).subtype) ⟨g, Subgroup.mem_top g⟩ v

private theorem characterRelations_top (ρ : Representation ℂ G V) (χ : G →* ℂˣ) :
    Jacquet.Localization.relations ρ (⊤ : Subgroup G)
        (χ.comp (⊤ : Subgroup G).subtype) =
      Representation.Coinvariants.ker (twist χ⁻¹ ρ) := by
  rw [Jacquet.Localization.relations_eq_twisted_ker]
  change Representation.Coinvariants.ker
    ((twist χ⁻¹ ρ).comp (⊤ : Subgroup G).subtype) = _
  exact coinvariantKer_top _

/-- The identity on representatives, from the equality of the character relations with the
ordinary relations of the inverse twist. -/
private def characterCoinvariantsEquiv (ρ : Representation ℂ G V) (χ : G →* ℂˣ) :
    Jacquet.Localization.Coinvariants ρ (⊤ : Subgroup G)
        (χ.comp (⊤ : Subgroup G).subtype) ≃ₗ[ℂ]
      Representation.Coinvariants (twist χ⁻¹ ρ) :=
  Submodule.quotEquivOfEq _ _ (characterRelations_top ρ χ)

/-- Ordinary coinvariants transported through an equivalence of representations. -/
private def coinvariantsEquiv {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) : Representation.Coinvariants ρ ≃ₗ[ℂ]
      Representation.Coinvariants σ :=
  LinearEquiv.ofLinearMap
    (Representation.Coinvariants.map ρ σ e.toIntertwiningMap)
    (Representation.Coinvariants.map σ ρ e.symm.toIntertwiningMap)
    (by
      apply Representation.Coinvariants.hom_ext
      ext v
      change Representation.Coinvariants.mk σ (e (e.symm v)) = _
      rw [e.apply_symm_apply]
      rfl)
    (by
      apply Representation.Coinvariants.hom_ext
      ext v
      change Representation.Coinvariants.mk ρ (e.symm (e v)) = _
      rw [e.symm_apply_apply]
      rfl)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The inverse of a smooth character. -/
private def inverseSmoothCharacter (θ : Induction.SmoothCharacter ℂ G) :
    Induction.SmoothCharacter ℂ G where
  toMonoidHom := θ.toMonoidHom⁻¹
  isOpen_ker := by
    convert θ.isOpen_ker using 1
    ext g
    change (θ.toMonoidHom g)⁻¹ = 1 ↔ θ.toMonoidHom g = 1
    exact inv_eq_one

/-- The character quotient equivalence from ordinary localization of the inverse twist. -/
private def compactLocalizationOfOrdinary (H : Subgroup G)
    (σ : Representation ℂ H V) (θ : Induction.SmoothCharacter ℂ G)
    (eOrd : Representation.Coinvariants
        (Induction.compactInduced H (twist (θ.toMonoidHom.comp H.subtype)⁻¹ σ)) ≃ₗ[ℂ]
      Representation.Coinvariants (twist (θ.toMonoidHom.comp H.subtype)⁻¹ σ)) :
    Jacquet.Localization.Coinvariants (Induction.compactInduced H σ)
        (⊤ : Subgroup G) (θ.toMonoidHom.comp (⊤ : Subgroup G).subtype) ≃ₗ[ℂ]
      Jacquet.Localization.Coinvariants σ (⊤ : Subgroup H)
        ((θ.toMonoidHom.comp H.subtype).comp (⊤ : Subgroup H).subtype) :=
  (characterCoinvariantsEquiv (Induction.compactInduced H σ) θ.toMonoidHom).trans
    ((coinvariantsEquiv (Induction.compactInductionTwistEquiv H
      (inverseSmoothCharacter θ) σ)).trans
        (eOrd.trans (characterCoinvariantsEquiv σ (θ.toMonoidHom.comp H.subtype)).symm))

/-- The equivalence, given Haar measures and a compatible quotient measure. -/
private theorem compactLocalizationOfCompatible
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hBasis : ∀ O : Set G, IsOpen O → (1 : G) ∈ O →
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ O)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    [MeasurableSpace H] [BorelSpace H] (μG : Measure G) (μH : Measure H)
    [IsHaarMeasure μG] [μG.Regular] [IsMulRightInvariant μG]
    [IsHaarMeasure μH] [μH.Regular] [IsMulRightInvariant μH]
    [MeasurableSpace (QuotientIntegration.LeftQuotient H)]
    [BorelSpace (QuotientIntegration.LeftQuotient H)]
    (ν : Measure (QuotientIntegration.LeftQuotient H)) [IsFiniteMeasureOnCompacts ν]
    (hν : QuotientIntegration.IsCompatible H μG μH ν)
    (σ : Representation ℂ H V) (hσ : IsSmooth σ)
    (θ : Induction.SmoothCharacter ℂ G) :
    Nonempty
      (Jacquet.Localization.Coinvariants (Induction.compactInduced H σ)
          (⊤ : Subgroup G) (θ.toMonoidHom.comp (⊤ : Subgroup G).subtype) ≃ₗ[ℂ]
        Jacquet.Localization.Coinvariants σ (⊤ : Subgroup H)
          ((θ.toMonoidHom.comp H.subtype).comp (⊤ : Subgroup H).subtype)) := by
  let τ := twist (θ.toMonoidHom.comp H.subtype)⁻¹ σ
  have hχ : IsOpen (((θ.toMonoidHom.comp H.subtype)⁻¹).ker : Set H) :=
    (inverseSmoothCharacter θ).isOpen_ker.preimage continuous_subtype_val
  have hτ : IsSmooth τ := (isSmooth_twist_iff _ σ hχ).mpr hσ
  exact ⟨compactLocalizationOfOrdinary H σ θ
    (LinearEquiv.ofBijective (Induction.compactCoinvariantDesc H τ ν hν.right_invariant)
      (Induction.compactCoinvariantIntegralBijective hBasis H hH μG μH ν hν V τ hτ))⟩

/-- Let `G` be a Hausdorff locally compact group in which the compact open subgroups form a
neighbourhood basis of the identity and every element lies in a compact open subgroup. For a
closed subgroup `H`, a smooth representation `σ` of `H` and a smooth character `θ` of `G`, the
`(G, θ)`-coinvariants of the compact induction `c-ind_H^G σ` are isomorphic to the
`(H, θ|_H)`-coinvariants of `σ`. -/
theorem compactLocalization_of_compactOpenSubgroups [T2Space G] [LocallyCompactSpace G]
    (hBasis : ∀ O : Set G, IsOpen O → (1 : G) ∈ O →
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ O)
    (hCover : ∀ g : G, ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ g ∈ K)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (σ : Representation ℂ H V) (hσ : IsSmooth σ) (θ : Induction.SmoothCharacter ℂ G) :
    Nonempty
      (Jacquet.Localization.Coinvariants (Induction.compactInduced H σ)
          (⊤ : Subgroup G) (θ.toMonoidHom.comp (⊤ : Subgroup G).subtype) ≃ₗ[ℂ]
        Jacquet.Localization.Coinvariants σ (⊤ : Subgroup H)
          ((θ.toMonoidHom.comp H.subtype).comp (⊤ : Subgroup H).subtype)) := by
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  borelize G
  borelize ↥H
  borelize (QuotientIntegration.LeftQuotient H)
  let μG : Measure G := haar
  let μH : Measure H := haar
  have hR := Haar.compactOpenCoverUnimodularity hCover
  let : IsMulRightInvariant μG := hR.1 μG
  let : IsMulRightInvariant μH := hR.2 H hH μH
  obtain ⟨ν, hν⟩ := QuotientIntegration.compatibleMeasureExists H hH μG μH
  let : ν.Regular := hν.regular
  exact compactLocalizationOfCompatible hBasis H hH μG μH ν hν σ hσ θ

end Langlands.Whittaker
