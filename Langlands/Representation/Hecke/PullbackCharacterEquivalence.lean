import Langlands.Representation.Hecke.CornerDetermination
import Langlands.Representation.Hecke.CornerTransport
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Equivalence of representations with corresponding Hecke characters

Let `d : G' ≃ₜ* G` be a measure-preserving isomorphism of topological groups carrying a compact
open subgroup `K'` of `G'` onto a compact open subgroup `K` of `G`. Let `ρ₁` be an irreducible
smooth representation of `G'` and `ρ₂` an irreducible smooth representation of `G`, each with a
nonzero vector fixed by its subgroup on which the Hecke algebra acts by a character, `χ₁` and
`χ₂`. If `χ₂` is `χ₁` composed with the pullback of Hecke algebras along `d`, then `ρ₂` is
equivalent to `ρ₁` transported to `G` by `d` (`nonempty_equiv_of_heckeCharacter_pullback`). See
the paired Markdown. -/

noncomputable section

open MeasureTheory

namespace Langlands.Hecke

variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace G'] [BorelSpace G']
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The corner action of a pulled back Hecke element on the representation pulled back along a
measure-preserving isomorphism is the corner action of the element itself. -/
theorem cornerAction_comp_pullback (d : G' ≃ₜ* G) (μ' : Measure G') (μ : Measure G)
    [μ'.IsHaarMeasure] [μ.IsHaarMeasure] (hd : MeasurePreserving d μ' μ)
    (K' : OpenSubgroup G') (hK' : IsCompact (K' : Set G')) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (hKK : ∀ x : G', x ∈ K' ↔ d x ∈ K)
    (ρ : Representation ℂ G W) (hρ : IsSmooth ρ) (hρd : IsSmooth (ρ.comp d.toMonoidHom))
    (e : HeckeAlgebra.Corner μ K hK) (b : fixedVectors (ρ.comp d.toMonoidHom) K'.toSubgroup)
    (b' : fixedVectors ρ K.toSubgroup) (hbb : (b : W) = b') :
    (cornerAction μ' (ρ.comp d.toMonoidHom) hρd K' hK'
        (HeckeAlgebra.Corner.pullback d μ' μ K' hK' K hK hd hKK e) b : W) =
      cornerAction μ ρ hρ K hK e b' := by
  rw [cornerAction_apply, cornerAction_apply, ← hbb]
  exact integratedAction_pullback d μ' μ hd ρ hρ hρd _ _

/-- **Equivalence from corresponding Hecke characters.** -/
theorem nonempty_equiv_of_heckeCharacter_pullback (d : G' ≃ₜ* G) (μ' : Measure G')
    (μ : Measure G) [μ'.IsHaarMeasure] [μ.IsHaarMeasure] (hd : MeasurePreserving d μ' μ)
    (K' : OpenSubgroup G') (hK' : IsCompact (K' : Set G')) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (hKK : ∀ x : G', x ∈ K' ↔ d x ∈ K)
    (ρ₁ : Representation ℂ G' V) (h₁ : IsSmooth ρ₁) (hirr₁ : ρ₁.IsIrreducible)
    (ρ₂ : Representation ℂ G W) (h₂ : IsSmooth ρ₂) (hirr₂ : ρ₂.IsIrreducible)
    (χ₁ : HeckeAlgebra.Corner μ' K' hK' →ₐ[ℂ] ℂ) (χ₂ : HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ)
    (a : fixedVectors ρ₁ K'.toSubgroup) (ha : (a : V) ≠ 0)
    (hχ₁ : ∀ e x, cornerAction μ' ρ₁ h₁ K' hK' e x = χ₁ e • x)
    (b : fixedVectors ρ₂ K.toSubgroup) (hb : (b : W) ≠ 0)
    (hχ₂ : ∀ e x, cornerAction μ ρ₂ h₂ K hK e x = χ₂ e • x)
    (hχ : χ₂ = χ₁.comp (HeckeAlgebra.Corner.pullback d μ' μ K' hK' K hK hd hKK)) :
    Nonempty (ρ₂.Equiv (ρ₁.comp d.symm.toMonoidHom)) := by
  have h₂d : IsSmooth (ρ₂.comp d.toMonoidHom) := isSmooth_comp d.toMonoidHom d.continuous h₂
  have hirr₂d : Representation.IsIrreducible (ρ₂.comp d.toMonoidHom) :=
    (isIrreducible_comp_continuousMulEquiv_iff ρ₂ d).2 hirr₂
  let bd : fixedVectors (ρ₂.comp d.toMonoidHom) K'.toSubgroup :=
    ⟨(b : W), fun k => by
      change ρ₂ (d k) (b : W) = b
      exact b.2 ⟨d k, (hKK k).1 k.2⟩⟩
  have key : Nonempty (ρ₁.Equiv (ρ₂.comp d.toMonoidHom)) :=
    nonempty_equiv_of_cornerAction_eq_zero_iff μ' K' hK' h₁ hirr₁ h₂d hirr₂d a bd ha hb
      fun e' => by
        obtain ⟨e, rfl⟩ := HeckeAlgebra.Corner.pullback_surjective d μ' μ K' hK' K hK hd hKK e'
        have h1 := cornerAction_comp_pullback d μ' μ hd K' hK' K hK hKK ρ₂ h₂ h₂d e bd b rfl
        rw [hχ₁, ← Subtype.coe_inj (a := cornerAction μ' (ρ₂.comp d.toMonoidHom) h₂d K' hK' _ bd),
          h1, hχ₂, hχ]
        have ha' : a ≠ 0 := fun h => ha (by rw [h]; rfl)
        simp only [AlgHom.comp_apply, Submodule.coe_zero, Submodule.coe_smul_of_tower,
          smul_eq_zero, ha', hb, or_false]
  obtain ⟨f⟩ := key
  exact ⟨(Representation.Equiv.mk f.symm.toLinearEquiv fun g => LinearMap.ext fun x => by
    have := LinearMap.congr_fun (f.symm.isIntertwining' (d.symm g)) x
    change f.symm.toLinearEquiv (ρ₂ (d (d.symm g)) x) = ρ₁ (d.symm g) (f.symm.toLinearEquiv x)
      at this
    rw [ContinuousMulEquiv.apply_symm_apply] at this
    exact this)⟩

end Langlands.Hecke
