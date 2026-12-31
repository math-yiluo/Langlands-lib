import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois
import Langlands.Endoscopy.TransferFactor.ArchInnerFormStatements
import Langlands.Endoscopy.TransferFactor.ArchIndependenceReduction

/-! # The identity twist at infinity -/

noncomputable section

section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]
  [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- When the twisting cochain is trivial, either coordinate of the relative cocycle
gives an ordinary invariant. Its pairing is the restriction of the character on `H¹(F,U)`. -/
private theorem coordinate (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (γG : affinePoints G (CommAlgCat.of F F))
    (t : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (s : Multiplicative (a.lattice K) →* ℂˣ) (f : a.scTorus ⟶ U)
    (κ : fixedDual (torusAction F K U)) (χ : TorusH1 F K U →* ℂˣ)
    (hχ : ∀ y v, HasSignValue F K U κ y v ↔ χ y = v)
    (hs : ∀ ν : a.scLattice K,
      κ.val (ofAdd (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)) =
      s (ofAdd (a.corootMap K ν)))
    (h : affinePoints a.cover (CommAlgCat.of F K))
    (x : (K ≃ₐ[F] K) → affinePoints a.scTorus.toGrp (CommAlgCat.of F K))
    (hy : coverPoints F K a h * GaloisPoint.extend F K G γG * (coverPoints F K a h)⁻¹ =
      torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t))
    (hx : ∀ σ, scTorusPoints F K a (x σ) = h * (σ • h)⁻¹) :
    ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val), z.val = x ∧
        IsDeltaIIIOneValue F K a γG t s (χ (torusH1Map F K f (lcClass z hz)))⁻¹ := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  let z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)) :=
    ⟨x, fun σ τ => by
      apply scTorusPoints_injective F K a
      rw [map_mul, scTorusPoints_smul, hx, hx, hx, smul_mul', smul_inv', mul_smul]
      group⟩
  have hz : IsLocallyConstant z.val := by
    refine IsLocallyConstant.desc _ (scTorusPoints F K a) ?_ (scTorusPoints_injective F K a)
    have he : scTorusPoints F K a ∘ z.val =
        (fun y => h * y⁻¹) ∘ (fun σ : K ≃ₐ[F] K => σ • h) := funext hx
    rw [he]
    exact (LocalDuality.InnerFormGalois.isLocallyConstant_smul h).comp _
  obtain ⟨κT, hp⟩ := exists_isDualPullback f κ
  obtain ⟨w, hw, -⟩ := existsUnique_hasSignValue F K a.scTorus a.scPreimage_isTorus κT (lcClass z hz)
  have hw' := (hχ _ _).mp (hasSignValue_torusH1Map F K _ _ f hp hw)
  refine ⟨z, hz, rfl, lcClass z hz, κT, ⟨z, hz, ⟨h, hy, hx⟩, rfl⟩, ?_, ?_⟩
  · exact MonoidHom.ext fun ν => (hp (toAdd ν)).trans (hs (toAdd ν))
  · rwa [inv_inv, hw']

end

/-- For the identity twist with cochain `1`, the two relative factors of
Langlands–Shelstad §3.7 agree for any two admissible systems of choices. -/
theorem innerFormQuasiSplitCompatibility : InnerFormQuasiSplitCompatibilityStatement.{u} := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  intro F K _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH v
    hd γH γH' γG γG' r r' hg hg' hr hr'
  obtain ⟨c, c', U, left, right, hc, rfl⟩ := hr
  obtain ⟨b, b', hb, hb', rfl⟩ := hr'
  unfold deltaIIIOneRel
  rw [dite_eq_left hc.deltaIIIOne]
  obtain ⟨_, κ, ⟨z, hz, ⟨h, h', x, x', hy, hy', hx⟩, rfl⟩, hs, hv⟩ :=
    hc.deltaIIIOne.choose_spec
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hs₁, hs₂, -⟩ := hs
  obtain ⟨χ, hχ⟩ := exists_hom_hasSignValue_iff U hc.quotient.isTorus κ
  simp only [mul_one] at hx
  obtain ⟨z₁, hz₁, hx₁, hv₁⟩ := coordinate (choiceWithTorus a₀ c.inclusion c.isMaximal)
    γG c.image c.sT left κ χ hχ hs₁ h x hy (fun σ => (hx σ).1)
  obtain ⟨z₂, hz₂, hx₂, hv₂⟩ := coordinate (choiceWithTorus a₀ c'.inclusion c'.isMaximal)
    γG' c'.image c'.sT right κ χ hχ hs₂ h' x' hy' (fun σ => (hx σ).2.1)
  have hclass : lcClass z hz = (torusH1Map F K left (lcClass z₁ hz₁))⁻¹ *
      torusH1Map F K right (lcClass z₂ hz₂) := by
    apply Subtype.ext
    apply Quotient.sound
    refine ⟨1, fun σ => ?_⟩
    change (affinePointsTarget _ (CommGroupScheme.groupHom left) (CommAlgCat.of F K)
      (z₁.val σ))⁻¹ * affinePointsTarget _ (CommGroupScheme.groupHom right) (CommAlgCat.of F K)
      (z₂.val σ) = (1 : affinePoints U.toGrp (CommAlgCat.of F K))⁻¹ * z.val σ * σ • 1
    rw [hx₁, hx₂, inv_one, one_mul, smul_one, mul_one, (hx σ).2.2]
  have hc₁ : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c :=
    { hc.choice with deltaIIIOne := ⟨_, hv₁⟩ }
  have hc₂ : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c' :=
    { hc.choice' with deltaIIIOne := ⟨_, hv₂⟩ }
  have ht₁ := choiceCentralizerLeTorus F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
    hd γH γG c hg hc₁
  have ht₂ := choiceCentralizerLeTorus F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
    hd γH' γG' c' hg' hc₂
  rw [deltaZeroIndependence F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v
        hd γH γG b c hg hb hc₁,
      deltaZeroIndependence F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v
        hd γH' γG' b' c' hg' hb' hc₂]
  unfold deltaZero deltaQuasiSplitPart
  rw [deltaIIIOneValueEq F K G _ _ _ _ _ ht₁ hv₁, deltaIIIOneValueEq F K G _ _ _ _ _ ht₂ hv₂,
      ← (hχ _ _).mp hv, hclass, map_mul, map_inv]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end
