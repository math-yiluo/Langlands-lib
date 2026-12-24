import Langlands.Endoscopy.CoTempered.MixedOperators
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor

/-! # Ratios of Rankin–Selberg normalizers for rows with prescribed parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open NormalizedIntertwining RankinSelberg _root_.Polynomial Filter _root_.Topology

universe u t l

/-- The single inversion factor of Mœglin and Waldspurger at parameter difference `z`,
with L-polynomial `P` and epsilon monomial `e`, for residue cardinality `q`. -/
def rowNormalizer (q : ℕ) (P : ℂ[X]) (e : ℂˣ × ℤ) (z : ℂ) : ℂ :=
  P.eval (spectralPoint q (1 + z)) /
    (P.eval (spectralPoint q z) * epsilonMonomial q e.1 e.2 z)

/-- Compare two Rankin–Selberg normalizers against the same contragredient row.
When the varying parameters have the same infinitesimal parameter, their quotient is
computed by the Euler and monodromy terms alone. -/
def RowFactorRatioStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (ψ : AdditiveCharacter F E) (ν : PadicAbelian.SelfDualHaar (fieldData F E) ψ)
    (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ {m n : ℕ} {d : Fin m → ℕ} (Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
      (B B' : ARep nonarchimedean (weilSubgroup F E) n),
    artinLambda F E (associatedArtinRep B) = artinLambda F E (associatedArtinRep B') →
    ∀ (P : MixedSign.Space.{u,max u l} F E (∑ i, d i))
      (Q Q' : MixedSign.Space.{u,max u l} F E (∑ _ : Fin 1, n))
      (ha : 0 < ∑ i, d i) (hb : 0 < ∑ _ : Fin 1, n),
    MixedOperators.HasParameter.{u,t,l} c Y P ha →
    MixedOperators.HasParameter.{u,t,l} c (fun _ : Fin 1 => B) Q hb →
    MixedOperators.HasParameter.{u,t,l} c (fun _ : Fin 1 => B') Q' hb →
    letI := (fieldData F E).topology
    letI := (fieldData F E).generalLinearTopologicalGroup (∑ i, d i)
    let K := E.asPadicField (p := p)
    ∀ (L L' : ℂ[X]) (e e' : ℂˣ × ℤ),
    IsBlockPairLPolynomial.{u,l} K ψ ν Q P.contragredient L →
    IsBlockPairEpsilonFactor.{u,l} K ψ ν Q P.contragredient e →
    IsBlockPairLPolynomial.{u,l} K ψ ν Q' P.contragredient L' →
    IsBlockPairEpsilonFactor.{u,l} K ψ ν Q' P.contragredient e' →
    let q := (fieldData F E).residueCardinality
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), rowNormalizer q L e z / rowNormalizer q L' e' z =
      ∏ i, monodromyFactor.{u,u} F E
        (tensorL (dualL (associatedArtinRep (Y i))) (associatedArtinRep B')) z /
        monodromyFactor.{u,u} F E
          (tensorL (dualL (associatedArtinRep (Y i))) (associatedArtinRep B)) z

end Langlands.Endoscopy.CoTempered
