import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # Comparing the two Weil matrices in the transfer factor -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover

open TransferFactor Data Parameter

universe u v w x y z

section
variable {W : Type u} [Group W] {Γ : Type v} [Group Γ]
  {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {ι : Type y} [Fintype ι] {n : ℕ}

/-- The cochain and the unmodified Tits representative for one LS §2.6 witness.
The same choice of coset representatives must work for every Weil element. -/
def ChiCoordinates (B : Subgroup (ComplexGL n × W)) (P : RootPairing ι ℤ X Y) (b : P.Base)
    (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)
    (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) (s c : W → ComplexGL n)
    (r : W → Multiplicative Y →* ℂˣ) (m : W → ComplexGL n) : Prop :=
  IsWeilChiDatum q ρX (pairingRootFinset P) χ ∧
  (∃ (Λ : Finset X) (S : X → Finset W) (v₀ v₁ : X → W),
    IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ ∧
    r = chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁) ∧
  (∀ w, ∃ ω, IsGaloisWeylTwist B P b ρY q j x s w ω (m w)) ∧
  ∀ w, c w = j (r w) * m w * s w

/-- Compare two sections by left translation through the common dual torus.
Used only on ratios proved to belong to its image. -/
def sectionParameter (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (h g : W → ComplexGL n) (w : W) : Multiplicative Y →* ℂˣ :=
  Function.invFun j (h w * (g w)⁻¹)

end

/-- Kaletha (4.5.1) for every pair of classical witnesses on the same torus.
Here `r₁` removes the central correction in the section of the endoscopic group.
Its inverse is the parameter of the comparing character. -/
def ComparisonMatricesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {Γ : Type v} [Group Γ] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
    {ι : Type y} [Fintype ι] {ιH : Type z} [Fintype ιH]
    (P : RootPairing ι ℤ X Y) (b : P.Base) (PH : RootPairing ιH ℤ X Y) (bH : PH.Base)
    (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)
    (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
    (x : ι → Multiplicative ℂ →* ComplexGL L.n) (xH : ιH → Multiplicative ℂ →* ComplexGL L.n)
    (s₀ sH cG cH : W → ComplexGL L.n) (c : W → Multiplicative Y →* ℂˣ),
    IsDualSplitting L.group P b j x s₀ → IsDualSplitting D.group PH bH j xH sH →
    IsChiEmbedding L.group P b ρX ρY q χ j x s₀ cG →
    IsChiEmbedding D.group PH bH ρX ρY q χ j xH sH cH →
    (∀ w, cH w = j (c w) * cG w) →
    let Gcoord := ChiCoordinates L.group P b ρX ρY q χ j x s₀ cG
    let Hcoord := ChiCoordinates D.group PH bH ρX ρY q χ j xH sH cH
    (∃ rG mG, Gcoord rG mG) ∧ (∃ rH mH, Hcoord rH mH) ∧
    ∀ rG mG rH mH, Gcoord rG mG → Hcoord rH mH →
    ∀ r₁ : W → Multiplicative Y →* ℂˣ,
    let h := fun w => j (r₁ w) * (mH w * sH w)
    let g := fun w => mG w * s₀ w
    (∀ w, h w = j (sectionParameter j h g w) * g w) ∧
    sectionParameter j h g = rG / rH * c * r₁ ∧
    ((∀ w, mH w * j (r₁ w) = j (r₁ w) * mH w) →
      ∀ w, j (sectionParameter j h g w) = mH w * (j (r₁ w) * sH w) * (g w)⁻¹)

end Langlands.Endoscopy.Cover
