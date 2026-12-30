import Langlands.Endoscopy.TransferFactor.WeilInnerTriangle
import Langlands.Endoscopy.TransferFactor.QuasiSplitPartNonzero

/-! # Transitivity of the relative factor for inner forms -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Rigid
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

namespace Inner

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Correction

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {A B C T : CommGroupScheme (Spec (CommRingCat.of F))}
  {l : A ⟶ T} {r : B ⟶ T} {κ : fixedDual (torusAction F K T)} {v w : ℂˣ}
  {x : (K ≃ₐ[F] K) → affinePoints A.toGrp (CommAlgCat.of F K)}
  {y : (K ≃ₐ[F] K) → affinePoints B.toGrp (CommAlgCat.of F K)}
  {z : (K ≃ₐ[F] K) → affinePoints C.toGrp (CommAlgCat.of F K)}

private theorem adjust_left (hA : IsTorus A.toGrp) (hT : IsTorus T.toGrp)
    (hv : PairValue x y l r κ v) (f : C ⟶ A)
    {κA : fixedDual (torusAction F K A)} (hp : IsDualPullback F K l κA κ)
    (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints A.toGrp (CommAlgCat.of F K)))
    (ha : IsLocallyConstant a.val) (hw : HasTorusValue F K A κA (lcClass a ha) w)
    (hx : ∀ σ, x σ = pts K f (z σ) * a.val σ) :
    PairValue z y (f ≫ l) r κ (v * w) := by
  obtain ⟨t, ht, he, hv⟩ := hv
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff T hT κ
  have hv' := (hχ _ _).mp hv
  have hw' := (hχ _ _).mp (hasTorusValue_torusH1Map hA hT l hp hw)
  rw [torusH1Map_lcClass_eq_mapCocycle] at hw'
  have hm := (map_mul χ _ _).trans (congrArg₂ (· * ·) hv' hw')
  rw [← lcClass_mulCocycle_eq] at hm
  refine ⟨_, _, ?_, (hχ _ _).mpr hm⟩
  intro σ
  change t.val σ * pts K l (a.val σ) = _
  rw [he, hx, map_mul, pts_comp, mul_inv_rev, mul_comm _ (pts K l (a.val σ)),
    mul_assoc _ _ (pts K r (y σ)), mul_inv_cancel_left]

private theorem adjust_right (hB : IsTorus B.toGrp) (hT : IsTorus T.toGrp)
    (hv : PairValue x y l r κ v) (f : C ⟶ B)
    {κB : fixedDual (torusAction F K B)} (hp : IsDualPullback F K r κB κ)
    (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints B.toGrp (CommAlgCat.of F K)))
    (ha : IsLocallyConstant a.val) (hw : HasTorusValue F K B κB (lcClass a ha) w)
    (hy : ∀ σ, y σ = pts K f (z σ) * a.val σ) :
    PairValue x z l (f ≫ r) κ (v * w⁻¹) := by
  obtain ⟨t, ht, he, hv⟩ := hv
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff T hT κ
  have hv' := (hχ _ _).mp hv
  have hw' := (hχ _ _).mp (hasTorusValue_torusH1Map hB hT r hp hw)
  rw [torusH1Map_lcClass_eq_mapCocycle] at hw'
  have hi := (map_inv χ _).trans (congrArg Inv.inv hw')
  have hm := (map_mul χ _ _).trans (congrArg₂ (· * ·) hv' hi)
  rw [← lcClass_invCocycle_eq, ← lcClass_mulCocycle_eq] at hm
  refine ⟨_, _, ?_, (hχ _ _).mpr hm⟩
  intro σ
  change t.val σ * (pts K r (a.val σ))⁻¹ = _
  rw [he, hy, map_mul, pts_comp]
  group

end Correction

private theorem cancel (a b c : ℂ) (hb : b ≠ 0) (u v w i j k : ℂˣ)
    (h : u * (v * j) = w * i * k⁻¹) :
    a / b * (u : ℂ) * (b * j / c * v) = a * i / (c * k) * w := by
  have he := congrArg Units.val h
  simp only [Units.val_mul, Units.val_inv_eq_inv_val] at he
  calc
    _ = b⁻¹ * b * (a / c * ((u : ℂ) * (v * (j : ℂ)))) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [inv_mul_cancel₀ hb, one_mul, he, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring

end Inner

open Langlands.Endoscopy.TransferFactor.Weil.Inner

/-- Langlands–Shelstad, Lemma 4.1.A for the relative factor of an inner form. -/
theorem innerFormRelativeFactorTransitivityCharZero :
    InnerFormRelativeFactorTransitivityCharZeroStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W _ _ L aL D q G G' H _ _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH v ψ u hd _ H₁ H₂ H₃ G₁ G₂ G₃ r₁₂ r₂₃ r₁₃ hreg₁ hreg₂ hreg₃ hr₁₂ hr₂₃ hr₁₃
  obtain ⟨c₁, c₂, T, l, r, h₁₂, rfl⟩ := hr₁₂
  obtain ⟨b₂, c₃, U, p, p', h₂₃, rfl⟩ := hr₂₃
  obtain ⟨b₁, b₃, V, s, s', h₁₃, rfl⟩ := hr₁₃
  unfold deltaIIIOneRel
  rw [dite_eq_left h₁₂.deltaIIIOne, dite_eq_left h₂₃.deltaIIIOne, dite_eq_left h₁₃.deltaIIIOne]
  obtain ⟨_, κ, ⟨z, hz, ⟨h₁, h₂, x₁, x₂, hh₁, hh₂, hx⟩, rfl⟩, hκ, hv⟩ :=
    h₁₂.deltaIIIOne.choose_spec
  obtain ⟨_, κ', ⟨t, ht, ⟨d₂, h₃, y₂, x₃, hd₂, hh₃, hy⟩, rfl⟩, hκ', hv'⟩ :=
    h₂₃.deltaIIIOne.choose_spec
  obtain ⟨_, ρ, ⟨q₀, hq₀, ⟨d₁, d₃, y₁, y₃, hd₁, hd₃, hu⟩, rfl⟩, hρ, hv''⟩ :=
    h₁₃.deltaIIIOne.choose_spec
  obtain ⟨f₁, A₁, hA₁, κ₁, w₁, ht₁, hs₁, hk₁, hf₁, ha₁, hκ₁, hw₁, hQ₁⟩ :=
    one_side (ψ := ψ) v hd h₁₂.choice h₁₃.choice hreg₁ h₁ d₁ hh₁ hd₁
  obtain ⟨f₂, A₂, hA₂, κ₂, w₂, ht₂, hs₂, hk₂, hf₂, ha₂, hκ₂, hw₂, hQ₂⟩ :=
    one_side (ψ := ψ) v hd h₁₂.choice' h₂₃.choice hreg₂ h₂ d₂ hh₂ hd₂
  obtain ⟨f₃, A₃, hA₃, κ₃, w₃, ht₃, hs₃, hk₃, hf₃, ha₃, hκ₃, hw₃, hQ₃⟩ :=
    one_side (ψ := ψ) v hd h₂₃.choice' h₁₃.choice' hreg₃ h₃ d₃ hh₃ hd₃
  have hdual := Triangle.dual (κ := κ) (κ' := κ') (ρ := ρ) hd h₁₂ h₂₃ h₁₃
    _ f₁ ht₁ hs₁ hk₁ hf₁ _ f₂ ht₂ hs₂ hk₂ hf₂ _ f₃ ht₃ hs₃ hk₃ hf₃ hκ hκ' hρ
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hp, -, -⟩ := hκ'
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hs, hs', -⟩ := hρ
  have hp₂ : IsDualPullback F K p κ₂ κ' := by
    intro ν
    rw [hκ₂]
    exact (hp ν).symm
  have hs₁' : IsDualPullback F K s κ₁ ρ := by
    intro ν
    rw [hκ₁]
    exact (hs ν).symm
  have hs₃' : IsDualPullback F K s' κ₃ ρ := by
    intro ν
    rw [hκ₃]
    exact (hs' ν).symm
  have hv₁₂ : PairValue x₁ x₂ l r κ h₁₂.deltaIIIOne.choose :=
    ⟨z, hz, fun σ => (hx σ).2.2, hv⟩
  have hv₂₃ : PairValue y₂ x₃ p p' κ' h₂₃.deltaIIIOne.choose :=
    ⟨t, ht, fun σ => (hy σ).2.2, hv'⟩
  have hv₁₃ : PairValue y₁ y₃ s s' ρ h₁₃.deltaIIIOne.choose :=
    ⟨q₀, hq₀, fun σ => (hu σ).2.2, hv''⟩
  have hv₂₃' := adjust_left (z := x₂) (sc a₀ b₂).scPreimage_isTorus h₂₃.quotient.isTorus
    hv₂₃ f₂.hom hp₂ A₂ hA₂ hw₂ (fun σ => by
      apply scTorusPoints_injective F K (sc a₀ b₂)
      rw [map_mul, hf₂, ha₂, (hx σ).2.1, (hy σ).1, smul_mul', smul_inv']
      group)
  have hv₁₃' := adjust_left (z := x₁) (sc a₀ b₁).scPreimage_isTorus h₁₃.quotient.isTorus
    hv₁₃ f₁.hom hs₁' A₁ hA₁ hw₁ (fun σ => by
      apply scTorusPoints_injective F K (sc a₀ b₁)
      rw [map_mul, hf₁, ha₁, (hx σ).1, (hu σ).1, smul_mul', smul_inv']
      group)
  have hv₁₃'' := adjust_right (z := x₃) (sc a₀ b₃).scPreimage_isTorus h₁₃.quotient.isTorus
    hv₁₃' f₃.hom hs₃' A₃ hA₃ hw₃ (fun σ => by
      apply scTorusPoints_injective F K (sc a₀ b₃)
      rw [map_mul, hf₃, ha₃, (hy σ).2.1, (hu σ).2.1, smul_mul', smul_inv']
      group)
  have hmul := pair_mul (sc a₀ c₁).scPreimage_isTorus (sc a₀ c₂).scPreimage_isTorus
    (sc a₀ c₃).scPreimage_isTorus h₁₂.quotient.isTorus h₂₃.quotient.isTorus
    h₁₃.quotient.isTorus hv₁₂ hv₂₃' hv₁₃'' hdual
  have hn := deltaQuasiSplitPart_ne_zero D q a₀ dsc dG dH ℓ pair art jH s₀ sH v hd
    (isStronglyRegularPoint_imageInG a₀ c₂ ht₂) h₁₂.choice'
  rw [hQ₁, hQ₂, hQ₃]
  exact Inner.cancel _ _ _ hn _ _ _ _ _ _ hmul

end Langlands.Endoscopy.TransferFactor.Weil
