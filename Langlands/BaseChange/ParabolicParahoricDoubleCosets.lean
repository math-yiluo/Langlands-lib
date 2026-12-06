import Langlands.BushnellKutzko.SplitTypeJacquet.StandardReduction
import Langlands.Representation.FiniteGeneralLinear.ParabolicDoubleCosets
import Langlands.Representation.Whittaker.Iwasawa

/-! # Reduction of parabolic and parahoric double cosets -/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u

private theorem lift_mem_parabolic {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}
    (B : BlockShape (m + 1)) {g : GeneralLinear (m + 1) 𝓀[F]}
    (hg : g ∈ B.parabolic 𝓀[F]) :
    (IntegralReduction.lift 𝒪[F] m g : GeneralLinear (m + 1) F) ∈ B.parabolic F := by
  rw [BlockShape.mem_parabolic_iff] at hg ⊢
  intro i j a b hij
  rw [IntegralReduction.lift_apply, hg i j a b hij, IntegralReduction.residueSection_zero]
  rfl

private theorem red_mem_parabolic_of_integral_parabolic {F : Type u} [Field F] [ValuativeRel F]
    {m : ℕ} (B : BlockShape (m + 1)) {g : Kint F m}
    (hg : (g : GeneralLinear (m + 1) F) ∈ B.parabolic F) :
    red F m g ∈ B.parabolic 𝓀[F] := by
  rw [BlockShape.mem_parabolic_iff] at hg ⊢
  intro i j a b hij
  rw [red_apply_eq_zero_iff, hg i j a b hij, map_zero]
  exact zero_lt_one

private theorem integral_doubleCoset_eq_iff {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}
    (B C : BlockShape (m + 1)) (k l : Kint F m) :
    DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C)) k.val =
        DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C)) l.val ↔
      DoubleCoset.mk (B.parabolic 𝓀[F]) (C.parabolic 𝓀[F]) (red F m k) =
        DoubleCoset.mk (B.parabolic 𝓀[F]) (C.parabolic 𝓀[F]) (red F m l) := by
  rw [DoubleCoset.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨p, hp, j, hj, heq⟩
    let j₀ : Kint F m := ⟨j, J0_le_Kint _ hj⟩
    have hpK : p ∈ Kint F m := by
      have h : p = l.val * j⁻¹ * k.val⁻¹ := by rw [heq]; group
      rw [h]
      exact mul_mem (mul_mem l.property (inv_mem j₀.property)) (inv_mem k.property)
    let p₀ : Kint F m := ⟨p, hpK⟩
    have hl : l = p₀ * k * j₀ := Subtype.ext heq
    refine ⟨red F m p₀, red_mem_parabolic_of_integral_parabolic B hp,
      red F m j₀, (red_mem_parabolic_iff (B := C) j₀).mpr hj, ?_⟩
    rw [hl, map_mul, map_mul]
  · rintro ⟨p, hp, j, hj, heq⟩
    let p₀ := IntegralReduction.lift 𝒪[F] m p
    let j₀ := (p₀ * k)⁻¹ * l
    have hpred : red F m p₀ = p := IntegralReduction.reduction_lift 𝒪[F] m p
    have hjred : red F m j₀ = j := by
      change red F m ((p₀ * k)⁻¹ * l) = _
      rw [map_mul, map_inv, map_mul, hpred, heq, inv_mul_cancel_left]
    have hp₀ : p₀.val ∈ B.parabolic F := lift_mem_parabolic B hp
    have hj₀ : j₀.val ∈ J0 F (blkOf C) :=
      (red_mem_parabolic_iff (B := C) j₀).mp (hjred.symm ▸ hj)
    refine ⟨p₀.val, hp₀, j₀.val, hj₀, ?_⟩
    exact congrArg Subtype.val (show l = p₀ * k * j₀ by
      change l = (p₀ * k) * ((p₀ * k)⁻¹ * l)
      rw [mul_inv_cancel_left])

/-- Integral representatives identify the parabolic and parahoric double
cosets over the local field with the two parabolic double cosets over
the residue field. -/
def ParabolicParahoricDoubleCosetsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] (m : ℕ) (B C : BlockShape (m + 1)),
    ∃ e : DoubleCoset.Quotient (B.parabolic F : Set (GeneralLinear (m + 1) F)) (J0 F (blkOf C)) ≃
        DoubleCoset.Quotient (B.parabolic 𝓀[F] : Set (GeneralLinear (m + 1) 𝓀[F]))
          (C.parabolic 𝓀[F]),
      ∀ k : Kint F m,
        e (DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C)) k.val) =
          DoubleCoset.mk (B.parabolic 𝓀[F]) (C.parabolic 𝓀[F]) (red F m k)

/-- Iwasawa decomposition gives integral representatives. Parabolic factors
lift from the residue field and the right parahoric is a full preimage. -/
theorem parabolicParahoricDoubleCosets : ParabolicParahoricDoubleCosetsStatement.{u} := by
  intro F _ _ m B C
  let localClass (k : Kint F m) := DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C)) k.val
  let residueClass (k : Kint F m) :=
    DoubleCoset.mk (B.parabolic 𝓀[F]) (C.parabolic 𝓀[F]) (red F m k)
  have hlocal : Function.Surjective localClass := by
    intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    obtain ⟨p, hp, k, hk, hg⟩ := Iwasawa.exists_upperTriangular_mul (valuation F) g
    refine ⟨⟨k, hk⟩, DoubleCoset.eq.mpr ⟨p, B.mem_parabolic_of_isUpperTriangular p hp,
      1, one_mem _, ?_⟩⟩
    simpa only [mul_one] using hg
  have hresidue : Function.Surjective residueClass := by
    intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact ⟨IntegralReduction.lift 𝒪[F] m g,
      congrArg (DoubleCoset.mk (B.parabolic 𝓀[F]) (C.parabolic 𝓀[F]))
        (IntegralReduction.reduction_lift 𝒪[F] m g)⟩
  let f := residueClass ∘ Function.surjInv hlocal
  have hf (k : Kint F m) : f (localClass k) = residueClass k :=
    (integral_doubleCoset_eq_iff B C _ _).mp (Function.surjInv_eq hlocal (localClass k))
  have hbij : Function.Bijective f := by
    constructor
    · intro q q' h
      obtain ⟨k, rfl⟩ := hlocal q
      obtain ⟨l, rfl⟩ := hlocal q'
      rw [hf, hf] at h
      exact (integral_doubleCoset_eq_iff B C k l).mpr h
    · intro q
      obtain ⟨k, rfl⟩ := hresidue q
      exact ⟨localClass k, hf k⟩
  exact ⟨Equiv.ofBijective f hbij, hf⟩

/-- The finite Weyl representatives of the residue double cosets give
representatives for the local double cosets by integral lifting. -/
theorem parabolicParahoricRepresentative_bijective (F : Type u) [Field F] [ValuativeRel F]
    (m : ℕ) (B C : BlockShape (m + 1)) :
    Function.Bijective (fun w : MinimalRepresentatives B C =>
      DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C))
        (IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w.val)⁻¹).val) := by
  obtain ⟨e, he⟩ := parabolicParahoricDoubleCosets F m B C
  have h (w : MinimalRepresentatives B C) :
      e (DoubleCoset.mk (B.parabolic F) (J0 F (blkOf C))
        (IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w.val)⁻¹).val) =
        Geometric.parabolicDoubleCoset 𝓀[F] B C w := by
    rw [he]
    change DoubleCoset.mk _ _ (IntegralReduction.reduction 𝒪[F] m
      (IntegralReduction.lift 𝒪[F] m (permutation (m + 1) 𝓀[F] w.val)⁻¹)) = _
    rw [IntegralReduction.reduction_lift]
    rfl
  have hbij := FiniteGeneralLinear.parabolicDoubleCoset_bijective (k := 𝓀[F]) B C
  constructor
  · intro w w' hw
    apply hbij.1
    exact (h w).symm.trans ((congrArg e hw).trans (h w'))
  · intro q
    obtain ⟨w, hw⟩ := hbij.2 (e q)
    exact ⟨w, e.injective ((h w).trans hw)⟩

end Langlands.BaseChange
