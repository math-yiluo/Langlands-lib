import Langlands.Endoscopy.TransferFactor.RelativeStatements

/-! # Whittaker normalization and the variants `Δ_D`, `Δ'` of the transfer factor

For a quasi-split group `G` over a nonarchimedean local field `F` and an endoscopic datum `D`, the
absolute factor `Δ_0 = Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV` of Langlands–Shelstad (3.7) depends on the
`F`-splitting through `Δ_I`. Kottwitz–Shelstad, *Foundations of twisted endoscopy* (1999), §5.3,
multiply it by the Langlands root number `ε_L(V, ψ)` of the virtual representation
`V = X^*(T_0) ⊗ ℂ - X^*(T_{H,0}) ⊗ ℂ` (the tori of the splittings of `G` and `H`), where the
splitting and the additive character `ψ` of `F` give the Whittaker datum. The product
`Δ_λ = ε_L(V, ψ) Δ_0` depends only on that Whittaker datum.

Kottwitz–Shelstad, *On splitting invariants and sign conventions in endoscopic transfer* (2012),
§5.1, introduce two variants for standard endoscopy:
* `Δ_D = Δ_I Δ_II Δ_III₁ Δ_III₂,D Δ_IV` with `Δ_III₂,D = ⟨γ, a(χ⁻¹)⟩⁻¹` (5.1.2), adapted to the
  renormalized Langlands correspondence;
* `Δ'`, the factor `Δ` for the endoscopic datum `(H, s⁻¹, ξ)`.

Their §5.5 sets `Δ_D^λ = ε_L(V, ψ) Δ_{D,0}` and `Δ'_λ = ε_L(V, ψ) Δ'_0`, with the same `ε_L(V, ψ)`
in both, where `Δ'_0` is `Δ_0` for `(H, s⁻¹, ξ)`.

The Library has no Artin root numbers, so the number `ε = ε_L(V, ψ)` is an input. The predicates
below say that a function `Δ` on pairs of points has the normalized values at every strongly
regular `γ_G` with admissible choices. They say nothing about other pairs.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Inverse

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n}

/-- `D'` is the endoscopic datum `(H, s⁻¹, ξ)` attached to `D = (H, s, ξ)` (Kottwitz–Shelstad
2012, §5.1): it has the same group `𝓗` and the element `s⁻¹`. -/
def IsInverseDatum (D D' : EndoscopicDatum L aL) : Prop :=
  D'.group = D.group ∧ D'.s = D.s⁻¹

end Inverse

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] {W : Type u} [Group W]
  {L : TwistedMatrixLGroup W} {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The choices `c` with the χ-data `χ = {χ_α}` replaced by `χ⁻¹ = {χ_α⁻¹}`, in both the field
form and the Weil group form. -/
def QuasiSplitChoice.invChi (c : QuasiSplitChoice F K L G H) : QuasiSplitChoice F K L G H :=
  { c with
    chi := fun α x => (c.chi α x)⁻¹
    weilChi := fun α w => (c.weilChi α w)⁻¹ }

@[simp]
theorem QuasiSplitChoice.invChi_invChi (c : QuasiSplitChoice F K L G H) :
    c.invChi.invChi = c := by
  cases c
  simp [QuasiSplitChoice.invChi]

end Choice

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
  (v : AbsoluteValue F ℝ)

/-- `Δ_III₂,D(γ_H, γ_G) = ⟨γ, a(χ⁻¹)⟩⁻¹` (Kottwitz–Shelstad 2012, (5.1.2)) for the choices `c`:
the inverse of `Δ_III₂` computed with the χ-data `χ⁻¹`. -/
def deltaIIITwoD (c : QuasiSplitChoice F K L G H) : ℂˣ :=
  (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
    (characterLattice.galoisRepresentation F K c.torus)
    (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
    (Abelianization.of c.image) c.invChi.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH)⁻¹

/-- `Δ_{D,0}(γ_H, γ_G) = Δ_I Δ_II Δ_III₁ Δ_III₂,D Δ_IV` (Kottwitz–Shelstad 2012, §5.1, quasi-split
`G`) for the choices `c`. Only the term `Δ_III₂` differs from `deltaZero`. -/
def deltaZeroD (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT : ℂ) *
    deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
    (deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT : ℂ) *
    (deltaIIITwoD D q pair s₀ sH c : ℂ) *
    (deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point : ℂ)

/-- `Δ` is the Whittaker normalized transfer factor `Δ_λ = ε Δ_0` (Kottwitz–Shelstad 1999, §5.3,
for standard endoscopy), where `ε` stands for `ε_L(V, ψ)` and the Whittaker datum is the one given
by the `F`-splitting `dsc` and `ψ`: `Δ(γ_H, γ_G) = ε Δ_0(γ_H, γ_G)` for every strongly regular
`γ_G` and all admissible choices for `(γ_H, γ_G)`. -/
def IsWhittakerNormalized (ε : ℂ)
    (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ) : Prop :=
  ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    IsStronglyRegularPoint F K γG →
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
    Δ γH γG = ε * deltaZero D q a₀ dsc pair s₀ sH v γG c

/-- `Δ` is the Whittaker normalized factor `Δ_D^λ = ε Δ_{D,0}` (Kottwitz–Shelstad 2012, (5.5.1),
for standard endoscopy), with `ε` standing for `ε_L(V, ψ)`: `Δ(γ_H, γ_G) = ε Δ_{D,0}(γ_H, γ_G)`
for every strongly regular `γ_G` and all admissible choices `c` for `(γ_H, γ_G)` such that the
choices `c.invChi` with the χ-data `χ⁻¹` are admissible too. -/
def IsWhittakerNormalizedD (ε : ℂ)
    (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ) : Prop :=
  ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    IsStronglyRegularPoint F K γG →
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c.invChi →
    Δ γH γG = ε * deltaZeroD D q a₀ dsc pair s₀ sH v γG c

/-- `Δ` is the Whittaker normalized factor `Δ'_λ = ε Δ'_0` (Kottwitz–Shelstad 2012, (5.5.2) and
the end of §5.5, for standard endoscopy): `D'` is the datum `(H, s⁻¹, ξ)` and `Δ` is the Whittaker
normalized factor `ε Δ_0` for `D'`, with the same `ε`. -/
def IsWhittakerNormalizedPrime (D' : EndoscopicDatum L aL) (ε : ℂ)
    (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ) : Prop :=
  IsInverseDatum D D' ∧ IsWhittakerNormalized D' q a₀ dsc dG dH ℓ pair art jH s₀ sH v ε Δ

/-- Two Whittaker normalized factors for the same `ε` agree at every pair with a strongly regular
`γ_G` and admissible choices. -/
theorem IsWhittakerNormalized.eq {ε : ℂ}
    {Δ Δ' : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ}
    (h : IsWhittakerNormalized D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ε Δ)
    (h' : IsWhittakerNormalized D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ε Δ')
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H} (hγ : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    Δ γH γG = Δ' γH γG := by
  rw [h γH γG c hγ hc, h' γH γG c hγ hc]

end Factor

end Langlands.Endoscopy.TransferFactor
