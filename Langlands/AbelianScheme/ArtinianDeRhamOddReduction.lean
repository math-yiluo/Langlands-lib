import Langlands.AbelianScheme.ArtinianDeRhamSplitDifferentials
import Langlands.AlgebraicGeometry.AffineDeRhamTotalPullback
import Langlands.Cohomology.ModuleComplex.CochainDifferentialRetract
import Langlands.Cohomology.ModuleComplex.CochainInvolutionSummand

/-! # Low-degree homotopy reduction on the negative de Rham summand -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Algebra Langlands.Cohomology.ModuleComplex
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 1200000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R]
  (B : AbelianScheme (Spec (CommRingCat.of R)))
  (U : Scheme.AffineOpenCover.{u} B.X.left)
  (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))

local notation "K" => exteriorCechTotal B.X.hom U
local notation "e" => exteriorOneShortComplexIso B.X.hom U

/-- Inversion acting on the signed Čech–de Rham total complex. -/
abbrev deRhamInversion : K ⟶ K :=
  exteriorCechTotalPullback ι[B.X].left (Over.w ι[B.X]) β hβ

lemma deRhamInversion_sq (hInv : Function.Involutive β) :
    deRhamInversion B U β hβ ≫ deRhamInversion B U β hβ = 𝟙 K :=
  exteriorCechTotalPullback_involutive ι[B.X].left (Over.w ι[B.X]) β hβ
    (inversion_left_sq B) hInv

/-- Negative eigencochains for scheme inversion. -/
abbrev oddDeRhamCochain := involutionCochain (deRhamInversion B U β hβ) (-1 : R)

variable [Algebra ℚ R]

/-- The first differential on the negative eigensubcomplex is monic because
its degree-zero cycles are constant functions fixed by inversion. -/
theorem mono_oddDeRhamCochain_d_zero :
    Mono ((oddDeRhamCochain B U β hβ).d 0 1) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hdx : ((K).d 0 1).hom x.val = 0 := congrArg Subtype.val hx
  let j := ShortComplex.π₁.mapIso e
  let z : C0 B.X.hom U := j.hom x.val
  have hz : D0 B.X.hom U z = 0 := by
    have h := ConcreteCategory.congr_hom (e).hom.comm₁₂ x.val
    change D0 B.X.hom U z = (e).hom.τ₂ (((K).d 0 1).hom x.val) at h
    rw [hdx, map_zero] at h
    exact h
  have hσ : (deRhamInversion B U β hβ).f 0 x.val = -x.val := by
    simpa only [neg_one_smul] using mem_involutionPart.mp x.property
  have hn : functionInversion B U β hβ 0 z = -z := by
    have h := ConcreteCategory.congr_hom
      (exteriorCechTotalPullback_zero ι[B.X].left (Over.w ι[B.X]) β hβ) x.val
    change (e).hom.τ₁ ((deRhamInversion B U β hβ).f 0 x.val) =
      functionInversion B U β hβ 0 z at h
    rw [hσ, map_neg] at h
    exact h.symm
  let y : signedFunctions B U β hβ (-1) 0 :=
    ⟨z, mem_involutionPart.mpr (by simpa only [neg_one_smul] using hn)⟩
  have hy : signedFunctionD B U β hβ (-1) 0 y = 0 :=
    Subtype.ext (congrArg Prod.fst hz)
  have hy₀ : y = 0 := signedFunctionD_neg_zero_injective B U β hβ
    (by simpa only [map_zero] using hy)
  have hz₀ : z = 0 := congrArg Subtype.val hy₀
  apply Subtype.ext
  exact j.toLinearEquiv.injective (hz₀.trans (map_zero j.toLinearEquiv).symm)

variable [IsLocalRing R] [IsArtinianRing R] [Finite U.I₀]

/-- The negative Čech–de Rham complex admits a homotopy model with zero
term in degree zero and zero differential out of degree one. -/
theorem nonempty_oddDeRhamCochain_reduction (hInv : Function.Involutive β) :
    Nonempty (LowDegreeCochainSplitting.Reduction (oddDeRhamCochain B U β hβ)) := by
  have hFlat := deRhamCochains_flat B U
  let : Module.Flat R (C1 B.X.hom U) := hFlat.1
  let : Module.Flat R (C2 B.X.hom U) := hFlat.2
  let : Module.Free R (C1 B.X.hom U) := free_of_flat_artinian
  let : Module.Free R (C2 B.X.hom U) := free_of_flat_artinian
  obtain ⟨h₀, h₁⟩ := splitDeRhamDifferentialImages B U β hβ hInv
  have hr₀ := exists_reverseMap_of_splitRange (ModuleCat.ofHom (D0 B.X.hom U)) h₀
  have hr₁ := exists_reverseMap_of_splitRange (ModuleCat.ofHom (D1 B.X.hom U)) h₁
  obtain ⟨r₀, hr₀⟩ := exists_reverseMap_of_iso_square
    (ShortComplex.π₁.mapIso e) (ShortComplex.π₂.mapIso e) (e).hom.comm₁₂ hr₀
  obtain ⟨r₁, hr₁⟩ := exists_reverseMap_of_iso_square
    (ShortComplex.π₂.mapIso e) (ShortComplex.π₃.mapIso e) (e).hom.comm₂₃ hr₁
  let σ := deRhamInversion B U β hβ
  let hs : (-1 : R) * (-1) = 1 := by simp
  let i := involutionCochainInclusion σ (-1)
  let p := involutionCochainProjection σ (-1) (deRhamInversion_sq B U β hβ hInv) (half R) hs
  let := mono_oddDeRhamCochain_d_zero B U β hβ
  exact (LowDegreeCochainSplitting.ofRetract i p
    (involutionCochainInclusion_projection σ (-1) _ _ hs (half_add_half R))
    r₀ r₁ hr₀ hr₁).nonempty_reduction

end Langlands.AbelianScheme
