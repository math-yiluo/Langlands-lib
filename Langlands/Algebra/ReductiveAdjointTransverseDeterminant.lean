import Langlands.Algebra.AdjointCentralizerTransverseAction
import Langlands.Algebra.ReductiveAdjointRank
import Mathlib.LinearAlgebra.Determinant

/-! # The transverse adjoint action on the derived ideal -/

open Function LieAlgebra Module Submodule

noncomputable section

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K (L ⧸ LieAlgebra.center K L)] (s : L)

local notation "D" => LieAlgebra.derivedSeries K L 1
local notation "C" => LieAlgebra.center K L
local notation "eCD" => centerProdDerivedEquiv (K := K) (L := L)
local notation "projD" => derivedPart (K := K) (L := L)
local notation "Z" => adjointCentralizer (K := K) s
local notation "W" => adjointCentralizer (K := K) (projD s)
local notation "P" => LinearMap.range (ad K L s)
local notation "Q" => LinearMap.range (ad K D (projD s))

/-- The derived-part projection restricts to the corresponding adjoint
centralizers. -/
def derivedAdjointCentralizerProjection : Z →ₗ[K] W :=
  ((projD).toLinearMap.comp (Z).incl.toLinearMap).codRestrict (W).toSubmodule (fun x ↦ by
    change ⁅projD s, projD (x : L)⁆ = 0
    rw [← LieHom.map_lie, (mem_adjointCentralizer_iff s (x : L)).mp x.2, map_zero])

@[simp]
theorem coe_derivedAdjointCentralizerProjection_apply (x : Z) :
    (derivedAdjointCentralizerProjection s x : D) = projD (x : L) :=
  rfl

/-- The ambient centralizer is the product of the center with the
centralizer of the derived part of the parameter inside the derived ideal. -/
def centerProdDerivedAdjointCentralizerEquiv : (C × W) ≃ₗ[K] Z := by
  let k := LinearMap.prodMap (LinearMap.id : C →ₗ[K] C) (W).incl.toLinearMap
  let f := (eCD).toLinearEquiv.toLinearMap.comp k
  have hf (w : C × W) : f w ∈ Z := by
    change ad K L s (eCD (w.1, (w.2 : D))) = 0
    rw [ad_eq_comp_derivedPart]
    have hw : ad K D (projD s) (w.2 : D) = 0 := w.2.2
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, derivedPart_centerProdDerivedEquiv,
      hw, map_zero]
  refine LinearEquiv.ofBijective (f.codRestrict (Z).toSubmodule hf) ⟨?_, ?_⟩
  · intro w z h
    have he := (eCD).injective (congrArg ((↑) : Z → L) h)
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext h₁ (Subtype.ext h₂)
  · intro x
    obtain ⟨⟨z, d⟩, hd⟩ := (eCD).surjective (x : L)
    have hx : projD (x : L) = d := by
      rw [← hd]
      exact derivedPart_centerProdDerivedEquiv z d
    have hd' : d ∈ W := by
      rw [← hx]
      exact (derivedAdjointCentralizerProjection s x).2
    exact ⟨(z, ⟨d, hd'⟩), Subtype.ext hd⟩

@[simp]
theorem coe_centerProdDerivedAdjointCentralizerEquiv_apply (z : C) (y : W) :
    (centerProdDerivedAdjointCentralizerEquiv s (z, y) : L) = (z : L) + ((y : D) : L) :=
  rfl

@[simp]
theorem derivedAdjointCentralizerProjection_centerProdDerived (z : C) (y : W) :
    derivedAdjointCentralizerProjection s (centerProdDerivedAdjointCentralizerEquiv s (z, y)) = y := by
  apply Subtype.ext
  change projD (eCD (z, (y : D))) = (y : D)
  exact derivedPart_centerProdDerivedEquiv z (y : D)

/-- The derived transverse range maps isomorphically to the ambient one. -/
def derivedAdjointRangeEquiv : Q ≃ₗ[K] P := by
  have h : P = (Q).map (D).incl.toLinearMap := by
    rw [ad_eq_comp_derivedPart, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (derivedPart_surjective (K := K) (L := L))), LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective (D).incl.toLinearMap (D).incl_injective _).trans
    (LinearEquiv.ofEq _ _ h.symm)

@[simp]
theorem coe_derivedAdjointRangeEquiv_apply (x : Q) :
    (derivedAdjointRangeEquiv s x : L) = ((x : D) : L) :=
  rfl

/-- The determinant of the transverse action depends only on the derived
parts of the parameter and the centralizer vector. -/
theorem det_adjointCentralizerTransverseAction_derivedPart (x : Z) :
    LinearMap.det (adjointCentralizerTransverseAction s x) =
      LinearMap.det (adjointCentralizerTransverseAction (projD s) (derivedAdjointCentralizerProjection s x)) := by
  let e := derivedAdjointRangeEquiv (K := K) s
  let A := adjointCentralizerTransverseAction s x
  let G := adjointCentralizerTransverseAction (projD s) (derivedAdjointCentralizerProjection s x)
  have h (y : Q) : A (e y) = e (G y) := by
    apply Subtype.ext
    change ad K L (x : L) (e y : L) = (e (G y) : L)
    rw [coe_derivedAdjointRangeEquiv_apply, coe_derivedAdjointRangeEquiv_apply, ad_eq_comp_derivedPart]
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, derivedPart_coe]
    rfl
  have he : A = e.toLinearMap ∘ₗ G ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro y
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] using h (e.symm y)
  change LinearMap.det A = LinearMap.det G
  rw [he, LinearMap.det_conj]

theorem isSemisimple_ad_derivedPart (hs : (ad K L s).IsSemisimple) :
    (ad K D (projD s)).IsSemisimple := by
  have hinv : (D).toSubmodule ∈ (ad K L s).invtSubmodule :=
    fun _ hx ↦ (D).lie_mem hx
  have h := hs.restrict hinv
  have he : (ad K L s).restrict (p := (D).toSubmodule) (q := (D).toSubmodule) hinv =
      ad K D (projD s) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ad K L s (x : L) = (ad K D (projD s) x : L)
    rw [ad_eq_comp_derivedPart]
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, derivedPart_coe]
    rfl
  exact he ▸ h

end Langlands.Algebra
