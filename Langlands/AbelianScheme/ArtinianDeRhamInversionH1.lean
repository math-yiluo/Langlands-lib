import Langlands.AbelianScheme.ArtinianDeRhamOddReduction
import Langlands.Cohomology.ModuleComplex.CochainInvolutionHomology

/-! # Inversion acts by minus one on first de Rham cohomology -/

noncomputable section

universe u

open CategoryTheory HomologicalComplex AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Algebra Langlands.Scheme Langlands.Cohomology.ModuleComplex
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024
set_option maxHeartbeats 1500000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (B : AbelianScheme (Spec (CommRingCat.of R)))
  (U : Scheme.AffineOpenCover.{u} B.X.left) [Finite U.I₀]
  (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)

local notation "f" => B.X.hom
local notation "K" => exteriorCechTotal B.X.hom U
local notation "σ" => deRhamInversion B U β hβ
local notation "Z" => involutionCochain (deRhamInversion B U β hβ) (1 : R)
local notation "e" => exteriorOneShortComplexIso B.X.hom U

omit [IsArtinianRing R] [Algebra ℚ R] [Finite U.I₀] in
private lemma oneFormInversion_neg_of_compatible (b : Cochains U (oneForms f) 0)
    (hb : cechD U (oneForms f) 0 b = 0) :
    oneFormInversion B U β hβ 0 b = -b := by
  obtain ⟨κ, _, ⟨E⟩⟩ := exists_finiteFreeRelativeDifferentials B
  let := Fintype.ofFinite κ
  have hIso : IsIso B.X.hom.appTop := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ inferInstance inferInstance inferInstance ⊤
  apply (oneCochainCoordinates f U E 0).injective
  funext i
  let w := oneCochainCoordinates f U E 0 b i
  have hw : cechD U (functions f) 0 w = 0 := by
    change cechD U (functions f) 0 (oneCochainCoordinates f U E 0 b i) = 0
    rw [← oneCochainCoordinates_cechD, hb, map_zero]
    rfl
  obtain ⟨r, hr, _⟩ := existsUnique_scalar_of_cechD_zero U f w hw
  rw [oneCochainCoordinates_inversion, map_neg, Pi.neg_apply]
  apply congrArg Neg.neg
  funext t
  change functionInversion B U β hβ 0 w t = w t
  rw [pullFunctions_apply, hr (β ∘ t),
    (tupleAlgHomOver ι[B.X].left (Over.w ι[B.X]) β hβ t).commutes, hr t]

include hInv in
private theorem even_deRhamCycle_is_boundary (x : (K).X 1)
    (hx : (K).d 1 2 x = 0) (he : (σ).f 1 x = x) :
    ∃ y : (K).X 0, (σ).f 0 y = y ∧ (K).d 0 1 y = x := by
  let e₀ := ShortComplex.π₁.mapIso e
  let e₁ := ShortComplex.π₂.mapIso e
  let v : C1 f U := e₁.hom x
  have hd : D1 f U v = 0 := by
    have h := ConcreteCategory.congr_hom (e).hom.comm₂₃ x
    change D1 f U v = (e).hom.τ₃ ((K).d 1 2 x) at h
    rw [hx, map_zero] at h
    exact h
  have hv : (functionInversion B U β hβ 1 v.1, oneFormInversion B U β hβ 0 v.2) = v := by
    have h := ConcreteCategory.congr_hom
      (exteriorCechTotalPullback_one ι[B.X].left (Over.w ι[B.X]) β hβ) x
    change e₁.hom ((σ).f 1 x) =
      (functionInversion B U β hβ 1 v.1, oneFormInversion B U β hβ 0 v.2) at h
    rw [he] at h
    exact h.symm
  let z : signedFunctions B U β hβ 1 1 := ⟨v.1, mem_involutionPart.mpr (by
    rw [one_smul]
    exact congrArg Prod.fst hv)⟩
  have hz : signedFunctionD B U β hβ 1 1 z = 0 :=
    Subtype.ext (congrArg Prod.fst hd)
  obtain ⟨y, hy⟩ := (signedFunction_even_exact_artinian B U β hβ hInv z).mp hz
  have ha : cechD U (functions f) 0 y.val = v.1 := congrArg Subtype.val hy
  have hyInv : functionInversion B U β hβ 0 y.val = y.val := by
    simpa only [one_smul] using mem_involutionPart.mp y.property
  let d := cochainMap U (exteriorD0 f) 0
  let w := v.2 - d y.val
  have hb : cechD U (oneForms f) 0 v.2 = cochainMap U (exteriorD0 f) 1 v.1 :=
    sub_eq_zero.mp (congrArg (fun t : C2 f U => t.2.1) hd)
  have hw : cechD U (oneForms f) 0 w = 0 := by
    change cechD U (oneForms f) 0 (v.2 - cochainMap U (exteriorD0 f) 0 y.val) = 0
    rw [map_sub, hb, cechD_cochainMap, ha, sub_self]
  have hwInv : oneFormInversion B U β hβ 0 w = w := by
    have hv₂ : oneFormInversion B U β hβ 0 v.2 = v.2 := congrArg Prod.snd hv
    change oneFormInversion B U β hβ 0 (v.2 - d y.val) = v.2 - d y.val
    rw [map_sub, hv₂, show oneFormInversion B U β hβ 0 (d y.val) =
        d (functionInversion B U β hβ 0 y.val) from
      pullOneForms_exteriorD0 ι[B.X].left (Over.w ι[B.X]) β hβ 0 y.val, hyInv]
  have hw₀ : w = 0 := eq_zero_of_eq_neg_of_rat (R := R)
    (hwInv.symm.trans (oneFormInversion_neg_of_compatible B U β hβ w hw))
  have hD : D0 f U y.val = v := Prod.ext ha (sub_eq_zero.mp hw₀).symm
  let y₀ := e₀.inv y.val
  have hy₀ : e₀.hom y₀ = y.val := e₀.toLinearEquiv.apply_symm_apply _
  refine ⟨y₀, e₀.toLinearEquiv.injective ?_, e₁.toLinearEquiv.injective ?_⟩
  · have h := ConcreteCategory.congr_hom
      (exteriorCechTotalPullback_zero ι[B.X].left (Over.w ι[B.X]) β hβ) y₀
    change e₀.hom ((σ).f 0 y₀) = functionInversion B U β hβ 0 (e₀.hom y₀) at h
    rw [hy₀, hyInv] at h
    exact h.trans hy₀.symm
  · have h := ConcreteCategory.congr_hom (e).hom.comm₁₂ y₀
    change D0 f U (e₀.hom y₀) = e₁.hom ((K).d 0 1 y₀) at h
    rw [hy₀, hD] at h
    exact h.symm

include hInv in
/-- Every even degree-one cycle is a boundary of an even degree-zero
cochain. -/
theorem isZero_evenDeRhamH1 : CategoryTheory.Limits.IsZero ((Z).homology 1) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hzero (x : (Z).homology 1) : x = 0 := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((Z).homologyπ 1)).mp inferInstance x
    let w := (Z).iCycles 1 z
    have hz : (Z).d 1 2 w = 0 :=
      ConcreteCategory.congr_hom ((Z).iCycles_d 1 2) z
    have hwD : (K).d 1 2 w.val = 0 := congrArg Subtype.val hz
    have hwInv : (σ).f 1 w.val = w.val := by
      simpa only [one_smul] using mem_involutionPart.mp w.property
    obtain ⟨y, hy, hy'⟩ := even_deRhamCycle_is_boundary B U β hβ hInv w.val hwD hwInv
    let y' : (Z).X 0 := ⟨y, mem_involutionPart.mpr (by rw [one_smul]; exact hy)⟩
    have hz' : (Z).toCycles 0 1 y' = z := by
      apply (ModuleCat.mono_iff_injective ((Z).iCycles 1)).mp inferInstance
      have h := ConcreteCategory.congr_hom (show (Z).toCycles 0 1 ≫ (Z).iCycles 1 = (Z).d 0 1 by
        unfold toCycles
        rw [liftCycles_i]) y'
      exact h.trans (Subtype.ext hy')
    rw [← hz']
    exact ConcreteCategory.congr_hom ((Z).toCycles_comp_homologyπ 0 1) y'
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

include hInv in
/-- Inversion is minus the identity on first relative de Rham cohomology. -/
theorem deRhamInversion_homology_one (x : (K).homology 1) :
    homologyMap σ 1 x = -x := by
  let T := (homologyMap σ 1).hom
  have hT : Function.Involutive T := by
    intro z
    have hSq : homologyMap σ 1 ≫ homologyMap σ 1 = 𝟙 _ := by
      rw [← homologyMap_comp, deRhamInversion_sq B U β hβ hInv, homologyMap_id]
    exact ConcreteCategory.congr_hom hSq z
  have h : x + T x ∈ involutionPart T 1 := by
    apply mem_involutionPart.mpr
    rw [map_add, hT, one_smul, add_comm]
  let q := involutionCochainHomologyEquiv σ (deRhamInversion_sq B U β hβ hInv)
    1 (half R) (one_mul _) (half_add_half R) 1
  let z : involutionPart T 1 := ⟨x + T x, h⟩
  let := ModuleCat.subsingleton_of_isZero (isZero_evenDeRhamH1 B U β hβ hInv)
  have hz : z = 0 := q.symm.injective (Subsingleton.elim _ _)
  exact eq_neg_of_add_eq_zero_right (congrArg Subtype.val hz)

/-- The negative cochain summand computes the entire degree-one
cohomology on the chosen inversion-compatible cover. -/
def oddDeRhamH1Iso :
    (oddDeRhamCochain B U β hβ).homology 1 ≅ (K).homology 1 := by
  let q := involutionCochainHomologyEquiv σ (deRhamInversion_sq B U β hβ hInv)
    (-1) (half R) (by simp) (half_add_half R) 1
  let i := homologyMap (involutionCochainInclusion σ (-1)) 1
  have hi : Function.Bijective i.hom := by
    constructor
    · intro x y h
      apply q.injective
      exact Subtype.ext h
    · intro x
      let z : involutionPart (homologyMap σ 1).hom (-1) := ⟨x,
        mem_involutionPart.mpr (by simpa only [neg_one_smul] using
          deRhamInversion_homology_one B U β hβ hInv x)⟩
      exact ⟨q.symm z, congrArg Subtype.val (q.apply_symm_apply z)⟩
  exact (LinearEquiv.ofBijective i.hom hi).toModuleIso

lemma oddDeRhamH1Iso_hom_apply (x : (oddDeRhamCochain B U β hβ).homology 1) :
    (oddDeRhamH1Iso B U β hβ hInv).hom x =
      homologyMap (involutionCochainInclusion σ (-1)) 1 x := rfl

end Langlands.AbelianScheme
