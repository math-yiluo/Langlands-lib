import Langlands.Covering.BrylinskiDeligne.SplitK2CoverSymplectic
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneUniversalProof
import Langlands.GroupTheory.UniversalCentralExtension

/-! # Splitting Kubota's cover

This file proves `KubotaCoverSplitIffStatement`. For every field `F`, commutative group `A`,
and Steinberg symbol `s : SteinbergSymbol F A`, the projection of Kubota's cover `KubotaCover s`
of `SL(2, F)` has a homomorphic section if and only if `s(a, b) = 1` for all units `a`, `b`.

* If `s` is trivial, Kubota's factor set is identically `1`, so the distinguished section
  `sectionMap (kubotaCocycle s)` is a homomorphism.
* If `F` is finite, every Steinberg symbol on it is trivial (`MooreSymbol.symbol_eq_one_of_finite`).
* If `F` is infinite, `SplitCoverSteinbergRootData.exists_unit_sq_ne_one_of_infinite` supplies a
  unit `t` with `t² ≠ 1`. The Steinberg group of `SL₂` over `F` is then perfect
  (`SteinbergGroup.isPerfect_of_rankOne`). Given a homomorphic section `σ`, the lift
  `kubotaSteinbergLift s` and `σ` composed with the matrix projection lie over the same map to
  `SL(2, F)`, so they agree (`IsCentralExtension.hom_eq_of_comp_eq`). The torus defect
  `h(a) h(b) h(ab)⁻¹` maps under the matrix projection to `1` and under the lift to
  `inl (s a b)⁻¹`. Equality of the lifts and injectivity of `inl` give `s(a, b) = 1`.
-/

noncomputable section

universe u v

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory Langlands.KTheory Langlands.KazhdanPatterson
open Langlands.NormalizedTwoCocycle.Extension
open scoped MatrixGroups

attribute [local instance] Langlands.trivialCoefficientAction

set_option autoImplicit false

namespace KubotaCoverSplitIff

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]

/-- The projection of Kubota's cover is a central extension. -/
theorem isCentralExtension_projection (s : SteinbergSymbol F A) :
    IsCentralExtension (projection (kubotaCocycle s)) := by
  refine ⟨projection_surjective _, ?_⟩
  rw [← range_inl_eq_ker_projection]
  rintro _ ⟨c, rfl⟩
  exact kubotaCover_inl_mem_center s c

/-- If a unit `t` of `F` has `t² ≠ 1`, a homomorphic section of Kubota's cover forces the
symbol to be trivial. -/
theorem symbol_eq_one_of_section (s : SteinbergSymbol F A) (t : Fˣ) (ht : (t : F) ^ 2 ≠ 1)
    (σ : SL(2, F) →* KubotaCover s) (hσ : ∀ g, projection (kubotaCocycle s) (σ g) = g)
    (a b : Fˣ) : s a b = 1 := by
  have : Group.IsPerfect (TypeASteinbergGroup 1 F) :=
    SteinbergGroup.isPerfect_of_rankOne (typeASteinbergData 1) rfl t ht
  have hL : kubotaSteinbergLift s = σ.comp (typeASteinbergProjection 1 F) := by
    apply (isCentralExtension_projection s).hom_eq_of_comp_eq
    rw [projection_comp_kubotaSteinbergLift]
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hσ]
  have h := kubotaSteinbergLift_torusDefect s a b
  rw [hL, MonoidHom.comp_apply, typeASteinbergProjection_torusDefect, map_one] at h
  have h' : (s a b)⁻¹ = 1 :=
    inl_injective (kubotaCocycle s) (h.symm.trans (map_one _).symm)
  exact inv_eq_one.mp h'

/-- For the trivial symbol, the distinguished section of Kubota's cover is a homomorphism. -/
def sectionHom (s : SteinbergSymbol F A) (hs : ∀ a b : Fˣ, s a b = 1) :
    SL(2, F) →* KubotaCover s where
  toFun := sectionMap (kubotaCocycle s)
  map_one' := rfl
  map_mul' g h := by
    rw [sectionMap_mul, kubotaCocycle_apply, kubotaFactor_apply, hs, hs, mul_one, map_one,
      one_mul]

end KubotaCoverSplitIff

open KubotaCoverSplitIff in
/-- **Kubota's cover splits only for the trivial symbol.** For every field `F` and every
Steinberg symbol `s`, Kubota's cover of `SL(2, F)` has a homomorphic section of its projection if
and only if `s(a, b) = 1` for all units `a`, `b`. -/
theorem kubotaCoverSplitIff : KubotaCoverSplitIffStatement.{u, v} := by
  intro F _ A _ s
  constructor
  · rintro ⟨σ, hσ⟩ a b
    rcases finite_or_infinite F with hF | hF
    · exact MooreSymbol.symbol_eq_one_of_finite s a b
    · obtain ⟨t, ht⟩ := SplitCoverSteinbergRootData.exists_unit_sq_ne_one_of_infinite F
      exact symbol_eq_one_of_section s t ht σ hσ a b
  · intro hs
    exact ⟨sectionHom s hs, fun _ => rfl⟩

end Langlands.Covering.BrylinskiDeligne
