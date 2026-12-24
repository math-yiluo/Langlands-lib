import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps

/-! # Conjugators for the change of Γ-splittings and Borel subgroups (statements)

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), (2.6.1),
(2.6.2) and §3.5, in the matrix model of `IsChiEmbedding`, for the fixed data of
`Weil.IsQuasiSplitTransferData`:

* `IsSplittingChangeConjugator`: an element `h` of the dual group and a function `gc` from `W` to
  `T̂` that compare the Γ-splitting `(j, b, x, s)` of a matrix L-group with a second Γ-splitting
  `(j', b', x', s)` with the same section `s` and the same root pairing: `Int h ∘ j = j'`, `Int h`
  carries each Tits element `n(ω_T(w)) s(w)` for the old data to one for the new data up to the
  factor `j'(gc w)`, and the cochain `r_p` of the old base times `gc` is a cochain of the new base
  up to a coboundary.
* `Weil.SplittingChangeConjugatorStatement`: such conjugators exist, for `ᴸG` and for `𝓗`,
  whenever admissible choices `c` are changed only in `s_T`, the bases, the embedding `T̂ → Ĝ` and
  the simple root homomorphisms.
* `Weil.DeltaZeroSplittingChangeReductionStatement`: the uniqueness of the value of `Δ_III₂`, the
  cocycle class statement for `a` and the existence of conjugators imply the splitting step
  `Weil.DeltaZeroSplittingChangeStatement` of the proof of Theorem 3.7.A.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

section Conjugator

variable {W : Type*} [Group W] {Γ : Type*} [Group Γ] {n : ℕ} {I : Type*} [Fintype I]
  {X : Type*} [AddCommGroup X] {Y : Type*} [AddCommGroup Y]

/-- `h` and `gc` compare the Γ-splitting `(j, b, x, s)` of the matrix L-group `grp` with the
Γ-splitting `(j', b', x', s)` (the same section `s` and root pairing `P`), for the χ-data `χ`
(Langlands–Shelstad (2.6.1), (2.6.2)):

* `h` lies in the dual group `grp ∩ (GL_n × 1)` and `Int h ∘ j = j'`;
* for every Tits element `m = n(ω_T(w))` of the old data at `w` (`IsGaloisWeylTwist`) there is
  one, `m'`, of the new data with `h (m s(w)) h⁻¹ = j'(gc w) m' s(w)`;
* for every choice of the data `Λ, S, v₀, v₁` of the χ-data cochain there are such data and
  `t ∈ T̂` with `r_b(w) · gc(w) · t (w t)⁻¹ = r_{b'}(w)`, where `r_b`, `r_{b'}` are the cochains
  `chiCochain` with the gauges `basePositive P b` and `basePositive P b'`. -/
def IsSplittingChangeConjugator (grp : Subgroup (ComplexGL n × W)) (P : RootPairing I ℤ X Y)
    (b b' : P.Base) (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)
    (χ : X → W → ℂˣ) (j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x x' : I → Multiplicative ℂ →* ComplexGL n) (s : W → ComplexGL n) (h : ComplexGL n)
    (gc : W → Multiplicative Y →* ℂˣ) : Prop :=
  ((h, 1) : ComplexGL n × W) ∈ grp ∧ (∀ t, h * j t * h⁻¹ = j' t) ∧
    (∀ w ω m, IsGaloisWeylTwist grp P b ρY q j x s w ω m →
      ∃ ω' m', IsGaloisWeylTwist grp P b' ρY q j' x' s w ω' m' ∧
        h * (m * s w) * h⁻¹ = j' (gc w) * (m' * s w)) ∧
    ∀ (Λ : Finset X) (S : X → Finset W) (v₀ v₁ : X → W),
      IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ →
      ∃ (Λ' : Finset X) (S' : X → Finset W) (v₀' v₁' : X → W) (t : Multiplicative Y →* ℂˣ),
        IsChiChoice q ρX (pairingRootFinset P) Λ' S' v₀' v₁' ∧ ∀ w,
          chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w *
              gc w * (t * (dualAct q ρY w t)⁻¹) =
            chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b')
              Λ' S' v₀' v₁' w

end Conjugator

namespace Weil

universe u

/-- Langlands–Shelstad (2.6.1), (2.6.2) for admissible choices, quasi-split `G` and strongly
regular `γ_G`, for the fixed data of `Weil.IsQuasiSplitTransferData`: when admissible choices `c`
for `(γ_H, γ_G)` are changed only in `s_T`, the bases of the root data, the embedding `T̂ → Ĝ` and
the simple root homomorphisms, and the changed choices are admissible, there are conjugators
(`IsSplittingChangeConjugator`) from the Γ-splitting `(c.dualTorus, c.base, c.rootHom, s₀)` of
`ᴸG = L.group` to the new one and from the Γ-splitting `(c.dualTorus, c.baseH, c.rootHomH, sH)`
of `𝓗 = D.group` to the new one, for the χ-data `c.weilChi`. -/
def SplittingChangeConjugatorStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H)
      (sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ)
      (base : c.rootDatum.Base) (baseH : c.rootDatumH.Base)
      (dualTorus : (Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
          ComplexGL L.n)
      (rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n)
      (rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, base := base, baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
          rootHomH := rootHomH } →
      (∃ (h : ComplexGL L.n) (gc : W → Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ),
        IsSplittingChangeConjugator L.group c.rootDatum c.base base
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          dualTorus c.rootHom rootHom s₀ h gc) ∧
      ∃ (h : ComplexGL L.n) (gc : W → Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ),
        IsSplittingChangeConjugator D.group c.rootDatumH c.baseH baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          dualTorus c.rootHomH rootHomH sH h gc

/-- The splitting step of Langlands–Shelstad's proof of Theorem 3.7.A (for the fixed data of
`Weil.IsQuasiSplitTransferData`) follows from the uniqueness of the value of `Δ_III₂` at
admissible choices, the cocycle class statement for the cocycle `a` of §3.5 and the existence of
conjugators between the Γ-splittings of admissible choices. -/
def DeltaZeroSplittingChangeReductionStatement : Prop :=
  DeltaIIITwoChoiceValueEqStatement.{u} → DeltaIIITwoChoiceCocycleClassStatement.{u} →
    SplittingChangeConjugatorStatement.{u} → DeltaZeroSplittingChangeStatement.{u}

end Weil

end Langlands.Endoscopy.TransferFactor
