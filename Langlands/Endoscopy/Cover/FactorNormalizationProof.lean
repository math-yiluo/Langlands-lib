import Langlands.Endoscopy.Cover.FactorNormalization

/-! # Pinning and Whittaker comparison at one admissible choice -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v w t r l

private theorem change_pairing (F K : Type u) [Field F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d d' : GaloisPinningData F K a.cover)
    (aData : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ)
    (u₀ u₁ : ℂˣ) (h₀ : IsDeltaIValue F K a d aData sT u₀)
    (h₁ : IsDeltaIValue F K a d' aData sT u₁) :
    ∃ (x y : TorusH1 F K a.scTorus) (κ : fixedDual (torusAction F K a.scTorus)),
      IsSplittingClass F K a d aData x ∧ IsSplittingClass F K a d' aData y ∧
      κ.val = scRestriction F K a sT ∧
      HasTorusValue F K a.scTorus κ (y / x) (u₁ / u₀) ∧
      HasTorusValue F K a.scTorus κ⁻¹ (y / x) (u₁ / u₀)⁻¹ := by
  obtain ⟨hd, ha, ax, x, κ, hax, hx, hk, hu⟩ := h₀
  obtain ⟨hd', ha', ay, y, κ', hay, hy, hk', hv⟩ := h₁
  have heq : κ' = κ := Subtype.ext (hk'.trans hk.symm)
  subst κ'
  refine ⟨x, y, κ, ⟨hd, ha, ax, hax, hx⟩, ⟨hd', ha', ay, hay, hy⟩, hk, ?_⟩
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := torusDuality F K a.scTorus a.scPreimage_isTorus
  rw [← he, ← he, map_inv, map_inv, MonoidHom.inv_apply, map_div, (he _ _ _).mpr hu,
    (he _ _ _).mpr hv]
  exact ⟨rfl, rfl⟩

private theorem move_comparison {m : ℂˣ} {f f' : ℂ} (h : f' = (m : ℂ) * f) (z b : ℂ) :
    f = z * b ↔ f' = ((m : ℂ) * z) * b := by
  rw [h, mul_assoc, mul_right_inj' m.ne_zero]

/-- The inverse datum uses the ratio of the new and old splitting pairings. -/
theorem pinningChange : PinningChangeLaw.{u,v,w,t,r,l} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D D' q G H _ _ _ _ a₀ _ _ d d' dG dH ℓ
    pair art jH s₀ sH vF γH γG c hD hreg hc hc' a m R f g
  have hpair := change_pairing F K G a d d' c.aData c.sT _ _
    (isDeltaIValue_deltaI F K a d c.aData c.sT hc.deltaI)
    (isDeltaIValue_deltaI F K a d' c.aData c.sT hc'.deltaI)
  have hI : choiceDeltaI a₀ d' c = (m : ℂ) * choiceDeltaI a₀ d c := by
    change (deltaI F K a d' c.aData c.sT : ℂ) = (↑(deltaI F K a d' c.aData c.sT /
      deltaI F K a d c.aData c.sT) : ℂ) * (deltaI F K a d c.aData c.sT : ℂ)
    rw [← Units.val_mul, div_mul_cancel]
  have hf : f d' = (m : ℂ) * f d := by
    dsimp only [f, pinnedWithoutIV]
    simp only [hI, mul_assoc]
  have hfg : ∀ e, g e = f e * R := fun _ => rfl
  have hg : g d' = (m : ℂ) * g d := by rw [hfg, hfg, hf, mul_assoc]
  refine ⟨hc.sT.trans hD.2, hpair, hfg, hf, hg, ?_⟩
  intro B A E Z Y _ _ _ _ _ C P j μ₁ p hp Δx z b
  have hb : b ≠ 0 := (μ₁ p).ne_zero
  have hmove := move_comparison hf z b
  have hmoveR : g d = z * b * R ↔ g d' = ((m : ℂ) * z) * b * R := by
    simpa only [mul_assoc] using move_comparison hg z (b * R)
  refine ⟨hmove, hmoveR, ?_, ?_, ?_⟩
  · intro h
    refine ⟨fun ε => by rw [h, mul_assoc], ?_⟩
    intro z'
    rw [hmove.mp h, mul_left_inj' hb, eq_comm]
  · intro h hR z'
    rw [hmoveR.mp h, mul_left_inj' hR, mul_left_inj' hb, eq_comm]
  · intro h ε
    have he : ε * g d = (ε * z) * b * R := by rw [h, mul_assoc, mul_assoc, mul_assoc]
    refine ⟨he, ?_, ?_⟩
    · intro Δ hΔ
      rw [hp, hΔ.2 γH γG c hreg hc]
      exact he
    · intro ε' he'
      rw [hg, ← mul_assoc, he', ← mul_assoc, he']
      exact ⟨rfl, rfl⟩

open EllipticSL2

/-- The quadratic rescaling cancels the change of pinning in both normalizations. -/
theorem ellipticNormalization : EllipticNormalizationLaw := by
  intro F _ _ d _ hl χ ρ θ hχ hθ s t b L γG p m f g
  have hcomp : ∀ a, f a = g a * (auxiliaryMu ρ hl p : ℂ) := fun a =>
    pinnedAuxiliary_comparison ρ hl hχ hθ s a p γG
  have hg : g (b * t) = m * g t := pinnedRoot_change hl t b p.val.2 γG
  have hf : f (b * t) = m * f t := by rw [hcomp, hcomp, hg, mul_assoc]
  have hm : m ≠ 0 := by
    intro h
    have hsq : m ^ 2 = 1 := normWeight_sq b.ne_zero
    rw [h] at hsq
    norm_num at hsq
  have hrescale (x : ℂ) : (m * L)⁻¹ * (m * x) = L⁻¹ * x := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hm]
  refine ⟨hf, hg, ?_, ?_, ?_⟩
  · rw [hf, hrescale]
  · change (m * L)⁻¹ * g (b * t) = L⁻¹ * g t
    rw [hg, hrescale]
  · rw [hf, hrescale, hcomp, ← mul_assoc]
    rfl

theorem factorNormalization : FactorNormalizationStatement.{u,v,w,t,r,l} :=
  ⟨pinningChange, ellipticNormalization⟩

end Langlands.Endoscopy.Cover
