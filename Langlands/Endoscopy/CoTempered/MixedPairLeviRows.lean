import Langlands.Endoscopy.CoTempered.MixedPairLevi

/-! # Whittaker normalization of the twisted Levi identification of two row quotients -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Whittaker
open RankinSelberg.TwoBlockJacquet Langlands.LocalFactor CommonClosure

section Levi

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ)
  {N : ℕ} {D : BlockShape N}

local notation "𝕋" => fieldData F E
local notation "𝔼" => E.asPadicField (p := p)

/-- On pure tensors, the twisted Levi identification of blocks `π` with the twisted blocks
`θ π` is the blockwise application of the block equivalences `e`. -/
theorem leviIdentification_twisted_tprod {w : Equiv.Perm (Fin D.length)}
    (hw : ∀ i, (w⁻¹ i).rev = i) (π : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D)
    (e : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,v} σ hσ hc π) π)
    (y : ∀ i, (π i : Type (max u v))) :
    TwistedGL.leviIdentification.{u,v,u} 𝔼 (K := F.Carrier) σ hσ hc D
        (twistedBlocks.{u,v} σ hσ hc π) π w (permutedShape_reverse_eq hw)
        (thetaBlocks_permuted_heq σ hσ hc hw π) e (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ (fun i => e i (y i)) :=
  TwistedGL.leviIdentification_tprod.{u,v,u} 𝔼 (K := F.Carrier) σ hσ hc D _ π w _ _ e y y
    (fun i => congr_arg_heq y (hw i))

set_option maxHeartbeats 1000000 in
/-- Twisted automorphisms `a i` of the row standard modules that fix nonzero Whittaker
functionals and lift twisted automorphisms `β i` of the row quotients through `q` give the
Whittaker normalization of the Levi identification of the quotients with block actions `β`. -/
theorem isNormalizedLeviQuotient_of_rows (ψW : AdditiveCharacter F E)
    {S : BlockRefinement D} {δ : ∀ i, NormalizedIntertwining.Blocks.{u, max u v} 𝕋 (S i)}
    {v₀ : ∀ i, Fin (S i).length → ℝ} {J : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D}
    (q : TwistedGL.RowMaps 𝔼 D S δ v₀ J)
    {w : Equiv.Perm (Fin D.length)} (hw : ∀ i, (w⁻¹ i).rev = i)
    (a : ∀ i, refinedBlocks 𝕋 D S δ v₀ i ≃ₗ[ℂ] refinedBlocks 𝕋 D S δ v₀ i)
    (ha : ∀ i, letI := (fieldData F E).topology
      ∀ g x, a i ((refinedBlocks 𝕋 D S δ v₀ i).representation g x) =
        (refinedBlocks 𝕋 D S δ v₀ i).representation (glTwist σ (D.size i) hσ g) (a i x))
    (Ω : ∀ i, letI := (fieldData F E).topology
      functionals (upperUnipotent (D.size i) E.field)
        (entrywiseCharacter ψW.complex (D.size i)) (refinedBlocks 𝕋 D S δ v₀ i).representation)
    (hΩ : ∀ i, Ω i ≠ 0) (hΩa : ∀ i x, (Ω i).val (a i x) = (Ω i).val x)
    (β : ∀ i, J i ≃ₗ[ℂ] J i)
    (hβ : ∀ i, letI := (fieldData F E).topology
      ∀ g x, β i ((J i).representation g x) =
        (J i).representation (glTwist σ (D.size i) hσ g) (β i x))
    (hq : ∀ i x, q i (a i x) = β i (q i x)) :
    TwistedGL.IsNormalizedLeviQuotient.{u,v,u} 𝔼 (K := F.Carrier) σ hσ hc ψW D S δ v₀
      (twistedBlocks.{u,v} σ hσ hc J) J q w
      (fun i => twistEquiv.{u,v} σ hσ hc (J i) (β i) (hβ i)) := by
  let := (fieldData F E).topology
  have h := permutedShape_reverse_eq hw
  have hJ := thetaBlocks_permuted_heq.{u,v} σ hσ hc hw J
  have hY := thetaBlocks_permuted_heq.{u,v} σ hσ hc hw (refinedBlocks 𝕋 D S δ v₀)
  have hLY := leviIdentification_twisted_tprod.{u,v} σ hσ hc hw (refinedBlocks 𝕋 D S δ v₀)
    (fun i => twistEquiv.{u,v} σ hσ hc (refinedBlocks 𝕋 D S δ v₀ i) (a i) (ha i))
  have hLJ := leviIdentification_twisted_tprod.{u,v} σ hσ hc hw J
    (fun i => twistEquiv.{u,v} σ hσ hc (J i) (β i) (hβ i))
  refine TwistedGL.isNormalizedLeviQuotient_of_tprod.{u,v,u} 𝔼 (K := F.Carrier) σ hσ hc ψW D S δ
    v₀ _ J q w _ h hJ (twistedBlocks.{u,v} σ hσ hc (refinedBlocks 𝕋 D S δ v₀)) hY
    (fun i => twistEquiv.{u,v} σ hσ hc (refinedBlocks 𝕋 D S δ v₀ i) (a i) (ha i)) Ω hΩ
    (fun y => ?_) (fun y => ?_)
  · exact (congrArg (tensorContraction (fun i => (Ω i).val)) (hLY y)).trans
      ((tensorContraction_tprod _ _).trans (Finset.prod_congr rfl fun i _ => hΩa i (y i)))
  · exact (congrArg (PiTensorProduct.map (fun i => (q i).toLinearMap)) (hLY y)).trans
      ((PiTensorProduct.map_tprod _ _).trans
        ((congrArg (PiTensorProduct.tprod ℂ) (funext fun i => hq i (y i))).trans
          (hLJ (fun i => q i (y i))).symm))

end Levi

end Langlands.Endoscopy.CoTempered.MixedOperators
