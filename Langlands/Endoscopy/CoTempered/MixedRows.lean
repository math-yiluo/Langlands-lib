import Langlands.Endoscopy.CoTempered.MixedOperators

/-! # Representations with Arthur's action for conjugate-self-dual families on `GL_N(E)` -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l

/-- Arthur's representation with Arthur's action exists (AGIKMS §1.4; Arthur, *The
endoscopic classification of representations*, §2.2). Let `Y` be a family of A-parameters
of the Weil group of `E`, each conjugate-self-dual of some parity for the conjugation of
`lift`, of total degree `N = ∑ j, d j > 0`. Let `σ` be the pinned twist (trivial exactly when
`lift = none`), `ψW` a `σ`-invariant additive character and `c` a full correspondence. Then
there is a representation of `GL_N(E)` whose L-parameter is `⊕ Y j` under `c`, irreducible of
finite length, with an operator intertwining the pinned twist of `σ` and normalized by
Arthur's Whittaker normalization for `ψW` on its standard module. -/
def ArthurRowStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    {n : ℕ} {d : Fin n → ℕ} (Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)),
    (∀ j, ∃ ε : ℂ, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (Y j).val ε) →
    0 < ∑ j, d j →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (_hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    Nonempty (MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c Y)

/-- The parity of the base of a block of shape `φ₀ ⊠ S₂`. If `A` has the shape `φ₀ ⊠ S₂`
(`MixedOperators.Shape`) and is conjugate-self-dual of parity `ε`, then `φ₀` and its swap
`swapRep φ₀` are conjugate-self-dual of parity `-ε`: the standard representation of the
Arthur `SL₂(ℂ)` is symplectic. -/
def ShapeParityStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) {N : ℕ}
    (A : ARep nonarchimedean (weilSubgroup F E) N) {ε : ℂ},
    HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) A.val ε →
    ∀ hA : MixedOperators.Shape A,
    HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (swapRep hA.base).val (-ε)

end Langlands.Endoscopy.CoTempered
