import Langlands.Stabilization.Local.Archimedean.HarishChandraMap
import Langlands.Algebra.HarishChandra.SplitCartanEquivalence

/-! # Root spaces under a regular twist of a split Cartan subalgebra -/

noncomputable section

set_option autoImplicit false

open LieModule

namespace Langlands.Stabilization.Local.Archimedean

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- A regular twist of a finite-dimensional Lie algebra maps the Cartan subalgebra onto
itself. -/
theorem IsRegularTwist.map_eq [FiniteDimensional ℂ L] {σ : L ≃ₗ⁅ℂ⁆ L}
    (hσ : IsRegularTwist H σ) : H.map σ.toLieHom = H := by
  let σH : H.toSubmodule →ₗ[ℂ] H.toSubmodule :=
    σ.toLieHom.toLinearMap.restrict (p := H.toSubmodule) (q := H.toSubmodule) hσ.1
  have hinj : Function.Injective σH := by
    intro y z hyz
    apply Subtype.ext
    exact σ.injective (congrArg Subtype.val hyz)
  have hsurj : Function.Surjective σH := LinearMap.injective_iff_surjective.mp hinj
  ext y
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hσ.1 z hz
  · intro hy
    obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
    exact ⟨z, z.2, congrArg Subtype.val hz⟩

/-- A regular twist maps the sum of the nonzero weight spaces into itself. -/
theorem IsRegularTwist.mapsTo_rootSubmodule [FiniteDimensional ℂ L] {σ : L ≃ₗ⁅ℂ⁆ L}
    (hσ : IsRegularTwist H σ) : ∀ x ∈ rootSubmodule H, σ x ∈ rootSubmodule H := by
  have hmap := hσ.map_eq
  let f := σ.ofSubalgebras H H hmap
  suffices h : rootSubmodule H ≤ (rootSubmodule H).comap σ.toLieHom.toLinearMap from
    fun x hx => h hx
  refine iSup₂_le fun χ hχ => ?_
  intro y hy
  rw [Submodule.mem_comap]
  have hcomp : (χ ∘ f.symm) ∘ f = χ := by
    funext z
    simp
  have hy' : y ∈ weightSpace L ((χ ∘ f.symm) ∘ f) := by rw [hcomp]; exact hy
  have hσy := (σ.mem_weightSpace_apply_iff hmap (χ ∘ f.symm) y).mpr hy'
  have hne : χ ∘ f.symm ≠ 0 := by
    intro h0
    apply hχ
    rw [← hcomp, h0]
    rfl
  exact Submodule.mem_iSup_of_mem (χ ∘ f.symm) (Submodule.mem_iSup_of_mem hne hσy)

/-- The sum of the nonzero weight spaces meets the Cartan subalgebra trivially. -/
theorem rootSubmodule_disjoint (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) :
    Disjoint (rootSubmodule H) H.toSubmodule := by
  have := hH.isLieAbelian
  have hind : iSupIndep fun χ : H → ℂ => (genWeightSpace L χ : Submodule ℂ L) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H L)
  have h0 := hind (0 : H → ℂ)
  rw [← hH.weightSpace_zero]
  refine (h0.mono ?_ ?_).symm
  · exact weightSpace_le_genWeightSpace L 0
  · exact iSup₂_mono fun χ _ => weightSpace_le_genWeightSpace L χ

/-- The Cartan subalgebra and the nonzero weight spaces together span the Lie algebra. -/
theorem rootSubmodule_sup (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) :
    rootSubmodule H ⊔ H.toSubmodule = ⊤ := by
  have htop : ⨆ χ : H → ℂ, (weightSpace L χ : Submodule ℂ L) = ⊤ :=
    LieSubmodule.iSup_toSubmodule_eq_top.mpr hH.iSup_weightSpace_eq_top
  rw [eq_top_iff, ← htop]
  refine iSup_le fun χ => ?_
  by_cases hχ : χ = 0
  · subst hχ
    rw [hH.weightSpace_zero]
    exact le_sup_right
  · exact le_sup_of_le_left (le_iSup₂_of_le χ hχ le_rfl)

theorem rootSubmodule_isCompl (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) :
    IsCompl (rootSubmodule H) H.toSubmodule :=
  ⟨rootSubmodule_disjoint hH, codisjoint_iff.mpr (rootSubmodule_sup hH)⟩

/-- For a regular twist `σ`, the map `x ↦ σ x - x` of `𝔮` is injective. -/
theorem IsRegularTwist.sub_injective [FiniteDimensional ℂ L]
    (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) {σ : L ≃ₗ⁅ℂ⁆ L}
    (hσ : IsRegularTwist H σ) :
    Function.Injective ((σ.toLieHom.toLinearMap - LinearMap.id).restrict
      (p := rootSubmodule H) (q := rootSubmodule H)
      (fun x hx => (rootSubmodule H).sub_mem (hσ.mapsTo_rootSubmodule x hx) hx)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx' : σ (x : L) - x = 0 := congrArg Subtype.val hx
  have hfix : σ (x : L) = x := sub_eq_zero.mp hx'
  have hmem : (x : L) ∈ rootSubmodule H ⊓ H.toSubmodule := ⟨x.2, hσ.2 x hfix⟩
  rw [(rootSubmodule_disjoint hH).eq_bot, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

/-- For a regular twist, `D_⋆(σ) = det(1 - σ | 𝔮)` is nonzero. -/
theorem IsRegularTwist.starDiscriminant_ne_zero [FiniteDimensional ℂ L]
    (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) {σ : L ≃ₗ⁅ℂ⁆ L}
    (hσ : IsRegularTwist H σ) : starDiscriminant H σ.toLieHom.toLinearMap ≠ 0 := by
  unfold starDiscriminant
  split_ifs with h
  swap
  · exact absurd hσ.mapsTo_rootSubmodule h
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  intro x hx
  have hx' : (x : L) - σ x = 0 := congrArg Subtype.val hx
  have hfix : σ (x : L) = x := (sub_eq_zero.mp hx').symm
  have hmem : (x : L) ∈ rootSubmodule H ⊓ H.toSubmodule := ⟨x.2, hσ.2 x hfix⟩
  rw [(rootSubmodule_disjoint hH).eq_bot, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

end Langlands.Stabilization.Local.Archimedean
