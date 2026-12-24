import Langlands.Endoscopy.CoTempered.MixedPairTwisted

/-! # Inputs for the twisted normalized operator on the middle term of the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l

/-- AGIKMS Theorem 1.9.1 (Arthur, Theorem 2.5.3) for a product of two rows: let `P`, `Q`, `R` be representations
with Arthur's actions of families `Y₁`, `Y₂`, `Y`, and let `R ≅ P × Q`. The twisted normalized
operator on `P × Q` with block actions Arthur's actions of `P` and `Q`, normalized by the pair
factors of `(P, Q)`, has a value at the exponents `(0, 0)`, and every such value is Arthur's
action of `R` transported along the isomorphism. -/
def MixedPairArthurStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
      (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ {m₁ m₂ m : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ} {d : Fin m → ℕ}
      {Y₁ : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d₁ j)}
      {Y₂ : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d₂ j)}
      {Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
      (P : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c Y₁)
      (Q : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c Y₂)
      (R : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c Y)
      (h₁ : 0 < ∑ j, d₁ j) (h₂ : 0 < ∑ j, d₂ j) (h : (∑ j, d₁ j) + ∑ j, d₂ j = ∑ j, d j)
      (ι : letI := (fieldData F E).topology
        R.rep.representation.Equiv
          (MixedOperators.pairModel.{u,l} h₁ h₂ h P.rep Q.rep 0 0).representation),
    (∃ U, MixedOperators.IsPairTwistedValue.{u,l} σ hσ hc ψW ν h₁ h₂ h P.rep P.rep Q.rep Q.rep
        P.action P.twists Q.action Q.twists U) ∧
      ∀ U, MixedOperators.IsPairTwistedValue.{u,l} σ hσ hc ψW ν h₁ h₂ h P.rep P.rep Q.rep Q.rep
        P.action P.twists Q.action Q.twists U → ∀ x, U (ι x) = ι (R.action x)

/-- Naturality of the twisted normalized operators on two-block products in the second
block: an intertwining map `f : Q → Q'` with `f ∘ αQ = αQ' ∘ f` carries the operator on
`P × Q` to the operator on `P × Q'`, both normalized by the pair factors of the same
reference blocks `(ρP, ρQ)` and with the same action `αP` on the first block. -/
def MixedPairNaturalityStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    (ψW : AdditiveCharacter F E)
    (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P ρP : MixedSign.Space.{u, max u l} F E a)
    {Q Q' : MixedSign.Space.{u, max u l} F E b} (ρQ : MixedSign.Space.{u, max u l} F E b)
    (αP : P ≃ₗ[ℂ] P)
    (hP : letI := (fieldData F E).topology
      ∀ g x, αP (P.representation g x) = P.representation (glTwist σ a hσ g) (αP x))
    (αQ : Q ≃ₗ[ℂ] Q)
    (hQ : letI := (fieldData F E).topology
      ∀ g x, αQ (Q.representation g x) = Q.representation (glTwist σ b hσ g) (αQ x))
    (αQ' : Q' ≃ₗ[ℂ] Q')
    (hQ' : letI := (fieldData F E).topology
      ∀ g x, αQ' (Q'.representation g x) = Q'.representation (glTwist σ b hσ g) (αQ' x))
    (f : letI := (fieldData F E).topology; Q.representation.IntertwiningMap Q'.representation),
    (∀ x, f (αQ x) = αQ' (f x)) →
    ∀ (U : MixedOperators.pairModel.{u,l} ha hb h P Q 0 0 ≃ₗ[ℂ]
        MixedOperators.pairModel.{u,l} ha hb h P Q 0 0)
      (U' : MixedOperators.pairModel.{u,l} ha hb h P Q' 0 0 ≃ₗ[ℂ]
        MixedOperators.pairModel.{u,l} ha hb h P Q' 0 0),
    MixedOperators.IsPairTwistedValue.{u,l} σ hσ hc ψW ν ha hb h P ρP Q ρQ αP hP αQ hQ U →
    MixedOperators.IsPairTwistedValue.{u,l} σ hσ hc ψW ν ha hb h P ρP Q' ρQ αP hP αQ' hQ' U' →
    ∀ v, MixedOperators.pairMap.{u,l} ha hb h P f (U v) = U' (MixedOperators.pairMap.{u,l} ha hb h P f v)

/-- AGIKMS Proposition 4.5.2, proof, the quotient of the middle block: in the setting of
`MixedNormalizedStatement`, the cokernel of `j₀ : low → Î₀` is the representation with
Arthur's action of the swapped mixed block `X k`; that is, `low → Î₀ → tgt₀` is a nonsplit
extension for some `tgt₀` attached to the family with the single member `swap (X k)`. -/
def MixedMiddleStructureStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {m : ℕ} {d : Fin (m + 1) → ℕ}
      (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k → TemperedA (X j)) →
    ∀ (hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (_hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
      (sub : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (Function.update (fun j => swapRep (X j)) k (diagonalA (X k))))
      (hat : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun j : Fin m => swapRep (X (k.succAbove j))))
      (low : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => diagonalA (X k)))
      (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
      (h₁ : 0 < ∑ j : Fin m, d (k.succAbove j)) (h₂ : 0 < ∑ _ : Fin 1, d k)
      (h : (∑ j : Fin m, d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j)
      (h₃ : 0 < ∑ _ : Fin 1, hX.e)
      (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ _ : Fin 1, d k)
      (j₀ : letI := (fieldData F E).topology
        low.rep.representation.IntertwiningMap
          (MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation)
      (ι : letI := (fieldData F E).topology
        sub.rep.representation.Equiv
          (MixedOperators.pairModel.{u,l} h₁ h₂ h hat.rep low.rep 0 0).representation)
      (ext : letI := (fieldData F E).topology
        MixedTransition.Extension sub.rep.representation
          (MixedOperators.pairModel.{u,l} h₁ h₂ h hat.rep
            (MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)) 0 0).representation
          tgt.rep.representation),
      (∀ x, ext.j x = MixedOperators.pairMap.{u,l} h₁ h₂ h hat.rep j₀ (ι x)) →
      ∃ (tgt₀ : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep (X k)))
        (ext₀ : letI := (fieldData F E).topology
          MixedTransition.Extension low.rep.representation
            (MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
            tgt₀.rep.representation),
        ∀ x, ext₀.j x = j₀ x

/-- AGIKMS Proposition 4.5.2, proof, holomorphy on the middle term (MW I.6.3, Lemma (ii),
with AGIKMS Lemma 1.7.3): in the setting of `MixedNormalizedStatement`, with `tgt₀` the
representation with Arthur's action of the swapped mixed block `X k`, the twisted
operator on `hat × Î₀` normalized by the pair factors of `(hat, tgt₀)`, with block actions
Arthur's action of `hat` and any `θ`-twisted automorphism `β` of `Î₀`, has a value at the
exponents `(0, 0)`. -/
def MixedMiddleHolomorphyStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {m : ℕ} {d : Fin (m + 1) → ℕ}
      (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k → TemperedA (X j)) →
    ∀ (hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
      (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (hat : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun j : Fin m => swapRep (X (k.succAbove j))))
      (tgt₀ : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep (X k)))
      (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
      (h₁ : 0 < ∑ j : Fin m, d (k.succAbove j)) (h₂ : 0 < ∑ _ : Fin 1, d k)
      (h : (∑ j : Fin m, d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j)
      (h₃ : 0 < ∑ _ : Fin 1, hX.e)
      (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ _ : Fin 1, d k)
      (β : MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2) ≃ₗ[ℂ]
        MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2))
      (hβ : letI := (fieldData F E).topology
        ∀ g x, β ((MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
            g x) =
          (MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
            (glTwist σ (∑ _ : Fin 1, d k) hσ g) (β x)),
    ∃ U, MixedOperators.IsPairTwistedValue.{u,l} σ hσ hc ψW ν h₁ h₂ h hat.rep hat.rep
      (MixedOperators.pairModel.{u,l} h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)) tgt₀.rep
      hat.action hat.twists β hβ U

/-- AGIKMS Proposition 4.5.2, proof, the change of normalization on the submodule: in the
setting of `MixedNormalizedStatement`, with `tgt₀` the representation with Arthur's action
of the swapped mixed block `X k`, let `c₀` be the value at `0` of the holomorphic extension
of the ratio of the normalizers at the diagonal and at the swapped mixed block. Then on
`hat × low`, with block actions Arthur's actions of `hat` and `low`, the twisted operator
normalized by the pair factors of `(hat, tgt₀)` has a value at the exponents `(0, 0)`, namely
`c₀` times the value of the operator normalized by the pair factors of `(hat, low)`. -/
def MixedPairRenormalizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {m : ℕ} {d : Fin (m + 1) → ℕ}
      (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k → TemperedA (X j)) →
    ∀ (_hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar (fieldData F E) ψW)
      (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (hat : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun j : Fin m => swapRep (X (k.succAbove j))))
      (low : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => diagonalA (X k)))
      (tgt₀ : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep (X k)))
      (h₁ : 0 < ∑ j : Fin m, d (k.succAbove j)) (h₂ : 0 < ∑ _ : Fin 1, d k)
      (h : (∑ j : Fin m, d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j) (c₀ : ℂ),
    ExtendsAtZero (fun z => MixedSign.normalizer lift ψ μ X k (diagonalA (X k)) z /
      MixedSign.normalizer lift ψ μ X k (swapRep (X k)) z) c₀ →
    ∀ U, MixedOperators.IsPairTwistedValue.{u,l} σ hσ hc ψW ν h₁ h₂ h hat.rep hat.rep low.rep low.rep
        hat.action hat.twists low.action low.twists U →
      ∃ U', MixedOperators.IsPairTwistedValue.{u,l} σ hσ hc ψW ν h₁ h₂ h hat.rep hat.rep low.rep
          tgt₀.rep hat.action hat.twists low.action low.twists U' ∧
        ∀ v, U' v = c₀ • U v

end Langlands.Endoscopy.CoTempered
