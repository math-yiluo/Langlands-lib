import Langlands.Representation.Archimedean.GKStableQuotient
import Langlands.Representation.RealReductive.CompactCartanMultiplicityOne
import Langlands.Representation.RealReductive.HarishChandraFiniteDual
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness

/-! # Common composition factors under translation to a wall -/

noncomputable section

open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- Every simple subquotient of a submodule occurs as a simple subquotient of the
ambient module. -/
theorem HasPrimaryCompositionFactors.of_injective
    {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R} {S : GKModule.{u, v, w''} R}
    {f : X.Space →ₗ[ℂ] Y.Space} (hf : X.IsIntertwiner Y f) (hinj : Function.Injective f)
    (h : Y.HasPrimaryCompositionFactors S) : X.HasPrimaryCompositionFactors S := by
  intro a b hab
  have hcov := covBy_map_of_leftInverse (stableMap f hf) (stableComap f hf)
    (stableMap_mono f hf) (stableComap_mono f hf) (stableComap_stableMap f hf hinj) hab
    fun c _ hc => stableMap_stableComap f hf c
      ((show c.val ≤ (stableMap f hf b).val from hc.le).trans LinearMap.map_le_range)
  have he := isEquivalent_subquotient f hf a b (stableMap f hf a) (stableMap f hf b)
    (fun x hx => Submodule.mem_map_of_mem hx) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [sub_self]; exact Submodule.zero_mem _⟩) (by
      intro x _
      refine ⟨?_, fun hx => Submodule.mem_map_of_mem hx⟩
      rintro ⟨y, hy, heq⟩
      rwa [← hinj heq])
  exact he.trans (h _ _ hcov)

private theorem exists_simple_quotient_of_hasFiniteLength {X : GKModule.{u, v, w} R}
    (hX : Nontrivial X.Space) (hlen : X.HasFiniteLength) :
    ∃ (S : GKModule.{u, v, w} R) (q : X.Space →ₗ[ℂ] S.Space), S.IsIrreducible ∧
      X.IsIntertwiner S q ∧ Function.Surjective q := by
  have hbot : (⊥ : X.StableLattice) < ⊤ := by
    change (⊥ : Submodule ℂ X.Space) < ⊤
    exact bot_lt_top
  obtain ⟨a, ha, hmax⟩ := hlen.2.has_min {a : X.StableLattice | a < ⊤} ⟨⊥, hbot⟩
  have hab : a ⋖ ⊤ := ⟨ha, fun b hab hb => hmax b hb hab⟩
  let e : X.Space →ₗ[ℂ] (⊤ : X.StableLattice).val := Submodule.topEquiv.symm.toLinearMap
  let q : X.Space →ₗ[ℂ] (X.subquotient a ⊤).Space :=
    (a.val.comap (⊤ : X.StableLattice).val.subtype).mkQ.comp e
  have hsurj : Function.Surjective e := Submodule.topEquiv.symm.surjective
  exact ⟨X.subquotient a ⊤, q, isIrreducibleGKModule_stableQuotient_of_covBy hab,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, (Submodule.mkQ_surjective _).comp hsurj⟩

/-- Translate from `χ` to `ψ` by the contragredient of `F` and back to `χ` by `F`. -/
abbrev roundTripTranslation (S F : GKModule.{u, v, w} R) [FiniteDimensional ℂ F.Space]
    (χ ψ : R.envelopingCenter → ℂ) (hR : R.IsInnerType) : GKModule.{u, v, w} R :=
  (S.translation F.finiteDual ψ hR).translation F χ hR

/-- If the round trip of each simple quotient of a nonzero finite-length translation
is primary with that quotient as its constituent type, the translation is primary. -/
theorem exists_hasPrimaryCompositionFactors_translation
    (X F : GKModule.{u, v, w} R) [FiniteDimensional ℂ F.Space]
    (hR : R.IsInnerType) (χ : R.envelopingCenter → ℂ) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hfin : ∀ z, IsEnvelopingCenterFinite R (X.tensor F).lieAction z)
    (hX : X.IsIrreducible) (hψ : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
    (hne : Nontrivial (X.translation F χ hR).Space)
    (hlen : (X.translation F χ hR).HasFiniteLength)
    (hround : ∀ (S : GKModule.{u, v, w} R) (q : (X.translation F χ hR).Space →ₗ[ℂ] S.Space),
      S.IsIrreducible → (X.translation F χ hR).IsIntertwiner S q → Function.Surjective q →
      (S.roundTripTranslation F χ ψ hR).HasPrimaryCompositionFactors S) :
    ∃ S : GKModule.{u, v, w} R, S.IsIrreducible ∧
      (X.translation F χ hR).HasPrimaryCompositionFactors S := by
  obtain ⟨S, q, hS, hq, hsurj⟩ := exists_simple_quotient_of_hasFiniteLength hne hlen
  have hq₀ : q ≠ 0 := by
    let : Nontrivial S.Space := hS.1
    obtain ⟨s, hs⟩ := exists_ne (0 : S.Space)
    obtain ⟨x, rfl⟩ := hsurj s
    exact fun h => hs (LinearMap.congr_fun h x)
  obtain ⟨i, hi, hiK, hiLie⟩ :=
    X.exists_injective_intertwiner_of_translation F S hR χ ψ hfin hX hψ q hq hq₀
  have hi' : X.IsIntertwiner (S.translation F.finiteDual ψ hR) i :=
    ⟨fun k x => Subtype.ext (hiK k x), fun Z x => Subtype.ext (hiLie Z x)⟩
  exact ⟨S, hS, (hround S q hS hq hsurj).of_injective
    (isIntertwiner_translationMap F χ hR hi') (translationMap_injective F χ hR hi' hi)⟩

end Langlands.RealReductive.GKModule
