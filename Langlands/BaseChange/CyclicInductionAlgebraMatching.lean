import Langlands.BaseChange.CyclicInductionTransfer

/-!
# Restriction of scalars over an algebra and matching of weighted orbital integrals

Let `F` be a field and `E` a commutative `F`-algebra with a basis `b` indexed by `Fin d`, for
instance the algebra `E_v = F_v ⊗_F E` at a place `v` of a number field `F` for a cyclic
extension `E/F` of degree `d`, which is a field when `v` has one place above it and a product
of copies of `F_v` when `v` splits. This file defines

* `algebraRestrictionMatrixAlgHom b m : M_m(E) → M_{md}(F)` and its restriction to units
  `algebraRestrictionEmbedding b m : GL_m(E) → GL_{md}(F)`, the embedding of Henniart–Herb
  3.1 for an algebra in place of a field: `E^m` is identified with `F^{md}` by `b`;
* `WeightedTransferMatchAt ι ω Δ μG μH φ f γ` and `AreWeightedTransferMatching`, matching of the
  orbital integrals of `f` on `GL_m(E)` with the orbital integrals of `φ` on `GL_{md}(F)`
  weighted by a character `ω`, through an embedding `ι` and a transfer factor `Δ`, in the form
  of Henniart–Herb 3.6 with the measures on the centralizers quantified as in `KappaMatchAt`.

The embedding `ι`, the character `ω` and the function `Δ` are parameters, so that one
definition serves every place `v` of a number field, as the matching of Henniart–Herb 7.5
does: there `ω = κ_v ∘ det` and `Δ` is the local transfer factor `Δ_v` of 7.5, defined at
every place. At a finite place where `E_v` is a field, with the globally chosen `e₀`, `Δ_v`
agrees with the transfer factor of Henniart–Herb 3.3 at the rational elements (7.5); at a place
that splits completely in `E`, `κ_v` is trivial. No measure is chosen or normalized inside a
definition. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory
open Langlands.QuotientIntegration
open Langlands.TraceFormula
open Langlands.JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

section Embedding

variable {F : Type u} [CommRing F] {E : Type v} [CommRing E] [Algebra F E] {d : ℕ}

/-- The `F`-algebra homomorphism `M_m(E) → M_{md}(F)` defined by an `F`-basis `b` of the
commutative `F`-algebra `E`: the block in position `(i, j)` of the image of `A` is the matrix in
the basis `b` of multiplication by `A i j`, and the index `(i, k) ∈ Fin m × Fin d` is read as
`finProdFinEquiv (i, k) ∈ Fin (m * d)`. For a field `E` it is given by the same formula as
`restrictionMatrixAlgHom`. -/
def algebraRestrictionMatrixAlgHom (b : Module.Basis (Fin d) F E) (m : ℕ) :
    Matrix (Fin m) (Fin m) E →ₐ[F] Matrix (Fin (m * d)) (Fin (m * d)) F :=
  (Matrix.reindexAlgEquiv F F finProdFinEquiv).toAlgHom.comp
    ((Matrix.compAlgEquiv (Fin m) (Fin d) F F).toAlgHom.comp
      (Algebra.leftMulMatrix b).mapMatrix)

/-- The embedding `GL_m(E) → GL_{md}(F)` defined by an `F`-basis `b` of the commutative
`F`-algebra `E`: the units of `algebraRestrictionMatrixAlgHom b m`. -/
def algebraRestrictionEmbedding (b : Module.Basis (Fin d) F E) (m : ℕ) :
    GeneralLinear m E →* GeneralLinear (m * d) F :=
  Units.map (algebraRestrictionMatrixAlgHom b m).toMonoidHom

end Embedding

section Matching

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
variable {E : Type v} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] {d m : ℕ}
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

open Classical in
/-- Matching at one `γ ∈ H = GL_m(E)` of the orbital integrals of `f : H → ℂ` with the
orbital integrals of `φ : G → ℂ`, `G = GL_{md}(F)`, weighted by the character `ω` of `G`,
through the homomorphism `ι : H → G` and the transfer factor `Δ : H → ℂ`, for the measures `μG`
on `G` and `μH` on `H`: for all right Haar measures `μTH` on the centralizer `H_γ` and `μTG` on
the centralizer `G_{ι γ}` that are the same measure on `G` after transport (by `ι` and by the
inclusion), and all quotient measures `νH`, `νG` compatible with `μH / μTH` and `μG / μTG`,

`Δ(γ) Λ^G_ω(φ, ι γ) = Λ^H(f, γ)`,

where `Λ^G_ω(φ, ι γ)` is the orbital integral of `φ` at `ι γ` weighted by `ω` when `ω` is
trivial on `G_{ι γ}`, and `0` otherwise. For a field `E`, `ι = restrictionEmbedding b m`,
`ω = κ ∘ det` and `Δ = inductionTransferFactor b κ σ₀ e₀` it is the condition `KappaMatchAt`
of Henniart–Herb 3.6. -/
def WeightedTransferMatchAt (ι : GeneralLinear m E →* GeneralLinear (m * d) F)
    (ω : GeneralLinear (m * d) F →* Circle) (Δ : GeneralLinear m E → ℂ)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ) (γ : GeneralLinear m E) :
    Prop :=
  ∀ (μTH : Measure (twistedCentralizer (MonoidHom.id (GeneralLinear m E)) γ))
    [μTH.IsHaarMeasure] [μTH.IsMulRightInvariant]
    (μTG : Measure (glCentralizer (ι γ))) [μTG.IsHaarMeasure] [μTG.IsMulRightInvariant]
    (νH : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (GeneralLinear m E)) γ)))
    (νG : Measure (LeftQuotient (glCentralizer (ι γ)))),
    IsCompatible (twistedCentralizer (MonoidHom.id (GeneralLinear m E)) γ) μH μTH νH →
    IsCompatible (glCentralizer (ι γ)) μG μTG νG →
    Measure.map
        (fun t : twistedCentralizer (MonoidHom.id (GeneralLinear m E)) γ =>
          ι (t : GeneralLinear m E)) μTH =
      Measure.map (fun t : glCentralizer (ι γ) => (t : GeneralLinear (m * d) F)) μTG →
    Δ γ * (if h : ∀ c ∈ glCentralizer (ι γ), ω c = 1 then
        weightedOrbitalIntegral ω (ι γ) h νG φ else 0) =
      orbitalIntegral γ νH f

/-- `φ` and `f` have matching orbital integrals for `ι`, `ω` and `Δ` (Henniart–Herb 3.6, with
an algebra `E` in place of a field): `WeightedTransferMatchAt` holds at every `γ ∈ GL_m(E)`
whose image `ι γ` is regular semisimple in `GL_{md}(F)`. -/
def AreWeightedTransferMatching (ι : GeneralLinear m E →* GeneralLinear (m * d) F)
    (ω : GeneralLinear (m * d) F →* Circle) (Δ : GeneralLinear m E → ℂ)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ) : Prop :=
  ∀ γ : GeneralLinear m E, IsRegularSemisimple (ι γ) →
    WeightedTransferMatchAt ι ω Δ μG μH φ f γ

end Matching

section Field

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d : ℕ}

/-- For a field `E`, `algebraRestrictionEmbedding b m` is `restrictionEmbedding b m`: the two
definitions are the same term. -/
theorem algebraRestrictionEmbedding_eq_restrictionEmbedding (b : Module.Basis (Fin d) F E)
    (m : ℕ) : algebraRestrictionEmbedding b m = restrictionEmbedding b m :=
  rfl

end Field

section KappaMatching

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {d m : ℕ}
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

/-- For a field `E`, matching for the embedding `restrictionEmbedding b m`, the character
`κ ∘ det` and the transfer factor `inductionTransferFactor b κ σ₀ e₀` is Henniart–Herb's
matching `AreKappaMatching b κ σ₀ e₀`: the two conditions unfold to the same proposition. -/
theorem areWeightedTransferMatching_iff_areKappaMatching (b : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E) (e₀ : E) (μG : Measure (GeneralLinear (m * d) F))
    (μH : Measure (GeneralLinear m E)) (φ : GeneralLinear (m * d) F → ℂ)
    (f : GeneralLinear m E → ℂ) :
    AreWeightedTransferMatching (restrictionEmbedding b m) (κ.comp GeneralLinear.determinant)
        (inductionTransferFactor b κ σ₀ e₀) μG μH φ f ↔
      AreKappaMatching b κ σ₀ e₀ μG μH φ f :=
  Iff.rfl

end KappaMatching

end Langlands.BaseChange
