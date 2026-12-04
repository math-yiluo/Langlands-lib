import Langlands.Global.AdelicTwistedPairingConeCoordinates
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof
import Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement

/-! # Coroot and central coordinates on `𝔞_Q`

For a standard parabolic subgroup `Q` (`Δ_0^Q = SQ`) the space `𝔞_Q ⊆ 𝔞_0` is the direct sum of
`𝔞_Q^G`, with basis the projected coroots `(α^∨)_Q`, `α ∈ Δ_0 ∖ Δ_0^Q`, and of `𝔞_G`. On the other
hand `𝔞_Q` is identified with `Hom(X^*(Q), ℝ)` (`toCharacterDual`) and, through a basis `e` of
`X^*(Q) ⊗ ℝ`, with `ℝ^n`. This module constructs the resulting linear isomorphism

`ℝ^{Δ_0 ∖ Δ_0^Q} × ℝ^m ≃ ℝ^n`, `(t, y) ↦ coordinates of ∑_α t_α (α^∨)_Q + ∑_r y_r c_r`,

for a basis `c` of `𝔞_G` (`corootCentreEquiv`), computes its inverse on the image of a vector of
`𝔞_0` (`corootCentreEquiv_symm_apply`) and its values on the coordinate vectors
(`corootCentreEquiv_single`). The parallelepiped spanned by these values is the one whose volume
is `vol(𝔞_Q^G / L_Q)` (`corootCovolume`; Arthur 1980, p.115). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Δf" => simpleFinset ν hG hi

/-! ### The projection `𝔞_0 → Hom(X^*(Q), ℝ)` -/

include hν in
/-- The map `𝔞_0 → Hom(X^*(Q), ℝ)` only depends on the projection to `𝔞_Q`: its kernel is the
span of the coroots of `Δ_0^Q`. -/
theorem toCharacterDual_levelProjection {J : Set Roots} (hJ : J ⊆ Δ) (H : V T) :
    toCharacterDual F i ν J (ArthurRelative.levelProjection hG hi ν D J H) =
      toCharacterDual F i ν J H := by
  have hker := (parabolicSpacesComparison F G hG T i hi ν hν D J hJ).2.2.2.1
  have hmem : H - ArthurRelative.levelProjection hG hi ν D J H ∈
      LinearMap.ker (toCharacterDual F i ν J) := by
    rw [hker]
    exact ArthurRelative.sub_levelProjection_mem_span hG hi D J H
  have h0 := LinearMap.mem_ker.mp hmem
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

include hG hi hν D in
/-- The map `𝔞_0 → Hom(X^*(Q), ℝ)` is injective on `𝔞_Q`. -/
theorem eq_zero_of_toCharacterDual_eq_zero {J : Set Roots} (hJ : J ⊆ Δ) {v : V T}
    (hv : v ∈ rootAnnihilator T J) (h0 : toCharacterDual F i ν J v = 0) : v = 0 := by
  have hbij := (parabolicSpacesComparison F G hG T i hi ν hν D J hJ).2.2.2.2
  have h := hbij.1 (a₁ := ⟨v, hv⟩) (a₂ := 0) (by
    rw [map_zero]
    exact h0)
  exact congrArg Subtype.val h

/-! ### The coordinates -/

variable {m n : ℕ}

/-- The vector `∑_α t_α (α^∨)_Q + ∑_r y_r c_r` of `𝔞_0`, for
`(t, y) ∈ ℝ^{Δ_0 ∖ Δ_0^Q} × ℝ^m`. -/
def corootCentreVector (SQ : Finset Roots) (c : Fin m → V T) :
    ((↥(Δf \ SQ) ⊕ Fin m) → ℝ) →ₗ[ℝ] V T :=
  (ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi)).comp
      (LinearMap.funLeft ℝ ℝ Sum.inl) +
    (Fintype.linearCombination ℝ c).comp (LinearMap.funLeft ℝ ℝ Sum.inr)

theorem corootCentreVector_apply (SQ : Finset Roots) (c : Fin m → V T)
    (s : (↥(Δf \ SQ) ⊕ Fin m) → ℝ) :
    corootCentreVector hG hi D SQ c s =
      ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi)
          (fun α => s (Sum.inl α)) + ∑ r, s (Sum.inr r) • c r := by
  simp only [corootCentreVector, LinearMap.add_apply, LinearMap.comp_apply,
    Fintype.linearCombination_apply]
  rfl

include hν in
/-- **Decomposition of the projection to `𝔞_Q`.** If `∑_r y_r c_r` is the projection `H_G` of
`H ∈ 𝔞_0` to `𝔞_G`, then the vector with coordinates `(ϖ_α(H))_α` and `y` is the projection `H_Q`
of `H` to `𝔞_Q`: `H_Q − H_G = ∑_α ϖ_α(H) (α^∨)_Q`. -/
theorem corootCentreVector_weightCoordinates {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (c : Fin m → V T) (H : V T) (y : Fin m → ℝ)
    (hy : ∑ r, y r • c r =
      ArthurRelative.levelProjection hG hi ν D ((Δf : Finset Roots) : Set Roots) H) :
    corootCentreVector hG hi D SQ c
        (Sum.elim (ArthurRelative.weightCoordinates hG hi ν D SQ Δf H) y) =
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H := by
  rw [corootCentreVector_apply]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hy, ArthurRelative.splitCoordinateVector_weightCoordinates hG hi D hν hSQ
    (coe_simpleFinset_subset hG hi) H]
  abel

include hν in
/-- The vectors `∑_α t_α (α^∨)_Q + ∑_r y_r c_r` lie in `𝔞_Q`, for `c_r ∈ 𝔞_G`. -/
theorem corootCentreVector_mem_rootAnnihilator {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    {c : Fin m → V T} (hcG : ∀ r, c r ∈ rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (s : (↥(Δf \ SQ) ⊕ Fin m) → ℝ) :
    corootCentreVector hG hi D SQ c s ∈ rootAnnihilator T (SQ : Set Roots) := by
  rw [corootCentreVector_apply]
  refine Submodule.add_mem _ (ArthurRelative.splitCoordinateVector_mem_rootAnnihilator hG hi D hν
    hSQ (coe_simpleFinset_subset hG hi) _) (Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ ?_)
  exact (mem_rootAnnihilator _ _).mpr fun β hβ =>
    (mem_rootAnnihilator _ _).mp (hcG r) β (hSQ hβ)

include hν in
/-- The coordinates `(t, y)` are determined by the vector `∑_α t_α (α^∨)_Q + ∑_r y_r c_r`, for
linearly independent `c_r ∈ 𝔞_G`. -/
theorem corootCentreVector_injective {SQ : Finset Roots} (hSQ : SQ ⊆ Δf) {c : Fin m → V T}
    (hc : LinearIndependent ℝ c)
    (hcG : ∀ r, c r ∈ rootAnnihilator T ((Δf : Finset Roots) : Set Roots)) :
    Function.Injective (corootCentreVector (ν := ν) hG hi D SQ c) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  rw [corootCentreVector_apply] at hs
  have hsum : ∑ r, s (Sum.inr r) • c r ∈ rootAnnihilator T ((Δf : Finset Roots) : Set Roots) :=
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hcG r)
  have hl : ∀ α : ↥(Δf \ SQ), s (Sum.inl α) = 0 := by
    intro α
    have h := congrArg (ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1) hs
    rw [map_add, ArthurRelative.weight_splitCoordinateVector hG hi D hν hSQ
      (coe_simpleFinset_subset hG hi) _ α,
      ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator hG hi ν D _ _ hsum, add_zero,
      map_zero] at h
    exact h
  have hr : ∀ r, s (Sum.inr r) = 0 := by
    have h0 : ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi)
        (fun α => s (Sum.inl α)) = 0 := by
      rw [show (fun α : ↥(Δf \ SQ) => s (Sum.inl α)) = 0 from funext hl, map_zero]
    rw [h0, zero_add] at hs
    exact fun r => Fintype.linearIndependent_iff.mp hc _ hs r
  funext b
  cases b with
  | inl α => exact hl α
  | inr r => exact hr r

/-- The linear map `(t, y) ↦` coordinates in `ℝ^n` of the image in `Hom(X^*(Q), ℝ)` of
`∑_α t_α (α^∨)_Q + ∑_r y_r c_r`. -/
def corootCentreCoordinateMap (SQ : Finset Roots) (J : Set Roots)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (c : Fin m → V T) : ((↥(Δf \ SQ) ⊕ Fin m) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (InducedInnerProductSesquilinear.coordinateMap e).comp
    ((toCharacterDual F i ν J).comp (corootCentreVector hG hi D SQ c))

theorem corootCentreCoordinateMap_apply (SQ : Finset Roots) (J : Set Roots)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (c : Fin m → V T) (s : (↥(Δf \ SQ) ⊕ Fin m) → ℝ) :
    corootCentreCoordinateMap hG hi D SQ J e c s =
      parameterCoordinates F _ e
        (toCharacterDual F i ν J (corootCentreVector hG hi D SQ c s)) :=
  rfl

include hν in
/-- The coordinate map is bijective when `c` is a basis of `𝔞_G`. -/
theorem corootCentreCoordinateMap_bijective {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots)) :
    Function.Bijective (corootCentreCoordinateMap hG hi D SQ J e c) := by
  subst hJ
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hcG : ∀ r, c r ∈ rootAnnihilator T ((Δf : Finset Roots) : Set Roots) := fun r => by
    rw [← hspan]
    exact Submodule.subset_span ⟨r, rfl⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    have h1 : toCharacterDual F i ν (SQ : Set Roots) (corootCentreVector hG hi D SQ c s) = 0 :=
      InducedInnerProductSesquilinear.coordinateMap_injective e (by
        rw [map_zero]
        exact hs)
    have h2 := eq_zero_of_toCharacterDual_eq_zero hG hi hν D hSQΔ
      (corootCentreVector_mem_rootAnnihilator hG hi hν D hSQ hcG s) h1
    exact corootCentreVector_injective hG hi hν D hSQ hc hcG (by
      rw [map_zero]
      exact h2)
  · intro Y
    obtain ⟨lam, rfl⟩ := InducedInnerProductGram.coordinateMap_surjective e Y
    obtain ⟨H, rfl⟩ := (parabolicSpacesComparison F G hG T i hi ν hν D (SQ : Set Roots)
      hSQΔ).2.2.1 lam
    have hmem : ArthurRelative.levelProjection hG hi ν D ((Δf : Finset Roots) : Set Roots) H ∈
        Submodule.span ℝ (Set.range c) := by
      rw [hspan]
      exact ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν
        (coe_simpleFinset_subset hG hi) H
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    refine ⟨Sum.elim (ArthurRelative.weightCoordinates hG hi ν D SQ Δf H) y, ?_⟩
    change InducedInnerProductSesquilinear.coordinateMap e
      (toCharacterDual F i ν (SQ : Set Roots) (corootCentreVector hG hi D SQ c _)) = _
    rw [corootCentreVector_weightCoordinates hG hi hν D hSQ c H y hy,
      toCharacterDual_levelProjection hG hi hν D hSQΔ]

/-- **Coroot and central coordinates on `𝔞_Q ≅ ℝ^n`.** The linear isomorphism
`ℝ^{Δ_0 ∖ Δ_0^Q} × ℝ^m ≃ ℝ^n`, for a basis `c` of `𝔞_G`. -/
def corootCentreEquiv {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots)) :
    ((↥(Δf \ SQ) ⊕ Fin m) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective (corootCentreCoordinateMap hG hi D SQ J e c)
    (corootCentreCoordinateMap_bijective hG hi hν D hSQ J hJ e hc hspan)

/-- **The coordinates of the image of a vector of `𝔞_0`.** If `∑_r y_r c_r = H_G`, then the
point of `ℝ^n` attached to `H ∈ 𝔞_0` has coordinates `((ϖ_α(H))_α, y)`. -/
theorem corootCentreEquiv_symm_apply {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (H : V T) (y : Fin m → ℝ)
    (hy : ∑ r, y r • c r =
      ArthurRelative.levelProjection hG hi ν D ((Δf : Finset Roots) : Set Roots) H) :
    (corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan).symm
        (parameterCoordinates F _ e (toCharacterDual F i ν J H)) =
      Sum.elim (ArthurRelative.weightCoordinates hG hi ν D SQ Δf H) y := by
  subst hJ
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  rw [LinearEquiv.symm_apply_eq]
  change _ = parameterCoordinates F _ e
    (toCharacterDual F i ν (SQ : Set Roots) (corootCentreVector hG hi D SQ c _))
  rw [corootCentreVector_weightCoordinates hG hi hν D hSQ c H y hy,
    toCharacterDual_levelProjection hG hi hν D hSQΔ]

/-- **The images of the coordinate vectors.** The coordinate vector of `α ∈ Δ_0 ∖ Δ_0^Q` goes
to the coordinates of the image of the coroot `α^∨` in `Hom(X^*(Q), ℝ)`, and the one of `r` to
the coordinates of the image of `c_r`. These are the vectors spanning the parallelepiped of
`corootCovolume`. -/
theorem corootCentreEquiv_single {SQ : Finset Roots} [DecidableEq (↥(Δf \ SQ) ⊕ Fin m)]
    (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (b : ↥(Δf \ SQ) ⊕ Fin m) :
    corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan (Pi.single b (1 : ℝ)) =
      parameterCoordinates F _ e (toCharacterDual F i ν J
        (Sum.elim (fun α : ↥(Δf \ SQ) => corootVector D α.1) c b)) := by
  subst hJ
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  change parameterCoordinates F _ e
    (toCharacterDual F i ν (SQ : Set Roots) (corootCentreVector hG hi D SQ c _)) = _
  congr 1
  rw [corootCentreVector_apply, ArthurRelative.splitCoordinateVector_apply]
  cases b with
  | inl α =>
    have hα : α.1 ∈ relativeRoots i :=
      simpleRelativeRoots_subset_relativeRoots i ν
        ((mem_simpleFinset hG hi).mp (Finset.mem_sdiff.mp α.2).1)
    have hcv : corootVector D α.1 = D.realCoroot ⟨α.1, hα⟩ := by
      simp only [corootVector, hα, ↓reduceDIte]
    have h2 : ∑ r, (Pi.single (Sum.inl α) (1 : ℝ) : (↥(Δf \ SQ) ⊕ Fin m) → ℝ) (Sum.inr r) • c r =
        0 := Finset.sum_eq_zero fun r _ => by
      rw [Pi.single_eq_of_ne (by simp), zero_smul]
    rw [h2, add_zero, Finset.sum_eq_single α]
    · rw [Pi.single_eq_same, one_smul, toCharacterDual_levelProjection hG hi hν D hSQΔ,
        Sum.elim_inl, hcv]
    · intro β _ hβ
      rw [Pi.single_eq_of_ne (by simpa using hβ), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | inr r =>
    have h1 : ∑ α : ↥(Δf \ SQ),
        (Pi.single (Sum.inr r) (1 : ℝ) : (↥(Δf \ SQ) ⊕ Fin m) → ℝ) (Sum.inl α) •
          ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
            (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν
              (coe_simpleFinset_subset hG hi (Finset.mem_sdiff.mp α.2).1)⟩) = 0 :=
      Finset.sum_eq_zero fun α _ => by
        rw [Pi.single_eq_of_ne (by simp), zero_smul]
    rw [h1, zero_add, Finset.sum_eq_single r]
    · rw [Pi.single_eq_same, one_smul, Sum.elim_inr]
    · intro β _ hβ
      rw [Pi.single_eq_of_ne (by simpa using hβ), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h

end Langlands.Global.ArthurTruncation
