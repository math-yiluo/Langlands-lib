import Langlands.Ngo.Local.InertiaWeylCriterion
import Langlands.Ngo.Local.CoinvariantDual
import Langlands.Ngo.Local.ImageDualProof
import Langlands.Endoscopy.DualWeylStabilizerProof

/-! # Characters of the image on inertia coinvariants -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Representation Multiplicative

universe u v w t z

variable {K : Type z} [Field K]

private theorem extend_character [IsAlgClosed K] {M N : Type w} [AddCommGroup M]
    [AddCommGroup N] (i : M →+ N) (hi : Function.Injective i)
    (κ : Multiplicative M →* Kˣ) :
    ∃ ψ : Multiplicative N →* Kˣ, ψ.comp i.toMultiplicative = κ := by
  apply ((imageDual i).2.2 K κ).mp
  intro x hx
  have h : x = 0 := (map_eq_zero_iff i hi).mp hx
  rw [h, ofAdd_zero, map_one]

variable {I : Type t} [Group I]

/-- Characters of the image are exactly restrictions of inertia-fixed characters. -/
theorem inertiaImage_iff_fixed_extension [IsAlgClosed K] {M N : Type w}
    [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ I M} {τ : Representation ℤ I N}
    (f : ρ.IntertwiningMap τ) (κ : Multiplicative M →* Kˣ) :
    (∃! χ : Multiplicative (inertiaImage f) →* Kˣ,
      χ.comp (inertiaImageProjection f).toMultiplicative = κ) ↔
    ∃ η : Multiplicative N →* Kˣ, η ∈ fixedDualPoints τ K ∧
      η.comp f.toLinearMap.toAddMonoidHom.toMultiplicative = κ := by
  constructor
  · rintro ⟨χ, hχ, -⟩
    obtain ⟨ψ, hψ⟩ := extend_character (inertiaImage f).subtype Subtype.val_injective χ
    refine ⟨_, (coinvariantDualEquiv τ K ψ).property, ?_⟩
    rw [← hχ, ← hψ]
    rfl
  · rintro ⟨η, hη, rfl⟩
    let ψ := (coinvariantDualEquiv τ K).symm ⟨η, hη⟩
    let χ := ψ.comp (inertiaImage f).subtype.toMultiplicative
    have he : χ.comp (inertiaImageProjection f).toMultiplicative =
        η.comp f.toLinearMap.toAddMonoidHom.toMultiplicative := rfl
    refine ⟨χ, he, fun ξ hξ => MonoidHom.ext fun a => ?_⟩
    obtain ⟨m, hm⟩ := inertiaImageProjection_surjective f a.toAdd
    rw [show a = ofAdd (inertiaImageProjection f m) from congrArg ofAdd hm.symm]
    exact DFunLike.congr_fun (hξ.trans he.symm) (ofAdd m)

/-- Transport of the root reflection subgroup depends only on matching reflections
and on the two characters agreeing on corresponding coroots. -/
theorem map_dualRootWeyl (D E : BasedDatum.{u,v,w})
    (e : D.I ≃ E.I) (ω : D.datum.weylGroup ≃* E.datum.weylGroup)
    (hω : ∀ i, ω (RootPairing.weylGroup.ofIdx D.datum i) =
      RootPairing.weylGroup.ofIdx E.datum (e i))
    (κ : Multiplicative D.Y →* Kˣ) (η : Multiplicative E.Y →* Kˣ)
    (h : ∀ i, κ (ofAdd (D.datum.coroot i)) = η (ofAdd (E.datum.coroot (e i)))) :
    (dualRootWeyl D κ).map ω.toMonoidHom = dualRootWeyl E η := by
  unfold dualRootWeyl
  rw [MonoidHom.map_closure]
  apply congrArg Subgroup.closure
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨e i, (h i).symm.trans hi, (hω i).symm⟩
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨_, ⟨i, (h i).trans hj, rfl⟩, hω i⟩

private theorem fixed_iff_inertia_le (E : BasedDatum.{u,v,w})
    [Module.IsTorsionFree ℤ (E.X ⧸ E.datum.rootSpan ℤ)]
    (w : I →* E.datum.weylGroup) (τ : Representation ℤ I E.Y)
    (hτ : IsWeylAction E w τ) (η : Multiplicative E.Y →* Kˣ) :
    η ∈ fixedDualPoints τ K ↔ w.range ≤ dualRootWeyl E η := by
  constructor
  · intro h s hs
    obtain ⟨σ, rfl⟩ := hs
    apply (dualWeylStabilizer E η _).mp
    intro y
    have hy := h σ⁻¹ y
    rw [hτ, map_inv, inv_inv] at hy
    exact hy
  · intro h σ y
    rw [hτ]
    exact (dualWeylStabilizer E η _).mpr (h (inv_mem (show w σ ∈ w.range from ⟨σ, rfl⟩))) y

/-- The geometric point criterion for the dual of the image of cocharacter coinvariants. -/
theorem inertiaWeylCriterion : InertiaWeylCriterionStatement.{u,v,w,t,z} := by
  intro I _ D E _ e ω hω w ρ τ hτ f hf hc K _ _ κ
  have compare (η : Multiplicative E.Y →* Kˣ)
      (hη : η.comp f.toLinearMap.toAddMonoidHom.toMultiplicative = κ) :
      η ∈ fixedDualPoints τ K ↔ w.range ≤ dualRootWeyl D κ := by
    have hr (i : D.I) : κ (ofAdd (D.datum.coroot i)) = η (ofAdd (E.datum.coroot (e i))) := by
      rw [← hη, ← hc]
      rfl
    rw [fixed_iff_inertia_le E _ τ hτ, MonoidHom.range_comp, ← map_dualRootWeyl D E e ω hω κ η hr]
    exact Subgroup.map_le_map_iff_of_injective ω.injective
  rw [inertiaImage_iff_fixed_extension]
  constructor
  · rintro ⟨η, h, hη⟩
    exact (compare η hη).mp h
  · intro h
    obtain ⟨η, hη⟩ := extend_character f.toLinearMap.toAddMonoidHom hf κ
    exact ⟨η, (compare η hη).mpr h, hη⟩

end Langlands.Ngo.Local
