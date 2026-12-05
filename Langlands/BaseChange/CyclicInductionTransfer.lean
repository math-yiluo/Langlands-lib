import Langlands.BaseChange.OrbitalIntegral
import Langlands.BaseChange.WeylIntegrationData
import Langlands.TraceFormula.AbstractSimpleWeightedStatement
import Langlands.LocalField.ResidueNormalization
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Transfer factors, `κ`-orbital integrals and matching for cyclic automorphic induction

Henniart–Herb, *Automorphic induction for `GL(n)` (over local nonarchimedean fields)*
(1995), §§3.1–3.6 (printed pp. 139–141). For a cyclic extension `E/F` of degree `d`, a
character `κ` of `F^×` and `m : ℕ`, write `G = GL_{md}(F)` and `H = GL_m(E)`.

* `restrictionEmbedding b m : H →* G`, the embedding defined by an `F`-basis `b` of `E`
  (HH 3.1);
* `charpolyResultant γ δ`, the resultant of the characteristic polynomials, which is
  `r(γ, δ) = ∏_{i,j} (c_i − d_j)` for the eigenvalues `c_i` of `γ` and `d_j` of `δ`, and
  `cyclicResultantProduct σ₀ d γ = ∏_{0 ≤ i < j ≤ d−1} r(σ₀^i γ, σ₀^j γ)` (HH 3.2);
* the transfer factors `inductionTransferFactorOne` (`Δ^{H,1}_G`, HH 3.2),
  `inductionTransferFactorTwo` (`Δ^{H,2}_G`, HH 3.3) and their product
  `inductionTransferFactor` (`Δ^H_G`, HH 3.3);
* `kappaOrbitalIntegral κ γ ν φ`, the orbital integral weighted by `κ ∘ det` (`Λ^G_κ`, HH 3.4);
* `KappaMatchAt` and `AreKappaMatching`, matching orbital integrals (HH 3.6), with the
  measures on the centralizers quantified as in `ConcordAt`;
* `IsKappaTransferCompatible`, the condition on `f` of HH Theorem 3.8 (ii) (printed p. 142).

No measure is chosen or normalized inside a definition. See the paired Markdown.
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

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d : ℕ}

/-- The `F`-algebra homomorphism `M_m(E) → M_{md}(F)` defined by an `F`-basis `b` of `E`:
the block in position `(i, j)` of the image of `A` is the matrix in the basis `b` of
multiplication by `A i j`, and the index `(i, k) ∈ Fin m × Fin d` is read as
`finProdFinEquiv (i, k) ∈ Fin (m * d)`. -/
def restrictionMatrixAlgHom (b : Module.Basis (Fin d) F E) (m : ℕ) :
    Matrix (Fin m) (Fin m) E →ₐ[F] Matrix (Fin (m * d)) (Fin (m * d)) F :=
  (Matrix.reindexAlgEquiv F F finProdFinEquiv).toAlgHom.comp
    ((Matrix.compAlgEquiv (Fin m) (Fin d) F F).toAlgHom.comp
      (Algebra.leftMulMatrix b).mapMatrix)

/-- Henniart–Herb's embedding `H = GL_m(E) → G = GL_{md}(F)` (HH 3.1), defined by the
identification of `E` with `F^d` given by the basis `b`: the units of
`restrictionMatrixAlgHom b m`. -/
def restrictionEmbedding (b : Module.Basis (Fin d) F E) (m : ℕ) :
    GeneralLinear m E →* GeneralLinear (m * d) F :=
  Units.map (restrictionMatrixAlgHom b m).toMonoidHom

@[simp] theorem restrictionEmbedding_val (b : Module.Basis (Fin d) F E) {m : ℕ}
    (h : GeneralLinear m E) :
    ((restrictionEmbedding b m h : GeneralLinear (m * d) F) :
        Matrix (Fin (m * d)) (Fin (m * d)) F) =
      restrictionMatrixAlgHom b m (h : Matrix (Fin m) (Fin m) E) :=
  rfl

/-- The entries of the restriction of scalars of `g` in the coordinates `finProdFinEquiv`. -/
theorem restrictionEmbedding_finProd (b : Module.Basis (Fin d) F E) {m : ℕ}
    (g : GeneralLinear m E) (i j : Fin m) (k l : Fin d) :
    (restrictionEmbedding b m g).val (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      (Algebra.leftMulMatrix b (g.val i j)) k l := by
  let e : Fin m × Fin d ≃ Fin (m * d) := finProdFinEquiv
  change (Algebra.leftMulMatrix b (g.val (e.symm (e (i, k))).1 (e.symm (e (j, l))).1))
      (e.symm (e (i, k))).2 (e.symm (e (j, l))).2 = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

end Embedding

section Resultant

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {m : ℕ}

/-- `r(γ, δ)` of Henniart–Herb 3.2: the resultant of the characteristic polynomials of `γ` and
`δ`. Both are monic of degree `m`, so it is `∏_{i,j} (c_i − d_j)` for the eigenvalues
`c_1, …, c_m` of `γ` and `d_1, …, d_m` of `δ` in a splitting field
(`Polynomial.resultant_eq_prod_roots_sub`). -/
def charpolyResultant (γ δ : GeneralLinear m E) : E :=
  Polynomial.resultant (γ : Matrix (Fin m) (Fin m) E).charpoly
    (δ : Matrix (Fin m) (Fin m) E).charpoly

/-- `Δ̃(γ) = ∏_{0 ≤ i < j ≤ d−1} r(σ₀^i γ, σ₀^j γ)` of Henniart–Herb 3.2, where `σ₀` acts on
`GL_m(E)` entrywise. -/
def cyclicResultantProduct (σ₀ : E ≃ₐ[F] E) (d : ℕ) (γ : GeneralLinear m E) : E :=
  ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
    charpolyResultant (entrywiseAut (σ₀ ^ (i : ℕ)) m γ) (entrywiseAut (σ₀ ^ (j : ℕ)) m γ)

open Classical in
/-- `Δ^{H,2}_G(γ) = κ(e₀ Δ̃(γ))` of Henniart–Herb 3.3, for a character `κ` of `F^×` and
`e₀ ∈ E`. It is `κ(a)` for the unit `a ∈ F^×` whose image in `E` is `e₀ Δ̃(γ)` when there is
one, and `0` otherwise. For `e₀ ≠ 0` with `σ₀ e₀ = (−1)^{m(d−1)} e₀` (HH Lemma 3.2) and `γ`
regular in `GL_{md}(F)`, the unit exists. -/
def inductionTransferFactorTwo (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E) (d : ℕ) (e₀ : E)
    (γ : GeneralLinear m E) : ℂ :=
  if h : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ₀ d γ then
    ((κ h.choose : Circle) : ℂ)
  else 0

end Resultant

section TransferFactor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] {d m : ℕ}

/-- `Δ^{H,1}_G(γ) = |D_G(γ)|_F^{1/2} |D_H(γ)|_E^{−1/2}` of Henniart–Herb 3.2, for the
embedding defined by `b`. `D_G` and `D_H` are `weylDiscriminant` on `GL_{md}(F)` and on
`GL_m(E)`, and `|x|_E` is written `|N_{E/F}(x)|_F`, the normalized absolute value of the
finite extension `E` of the local field `F`. The value is `0` when `D_H(γ) = 0`. -/
def inductionTransferFactorOne (b : Module.Basis (Fin d) F E) (γ : GeneralLinear m E) : ℝ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (weylDiscriminant (restrictionEmbedding b m γ))) /
    Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (Algebra.norm F (weylDiscriminant γ)))

/-- Henniart–Herb's transfer factor `Δ^H_G(γ) = Δ^{H,1}_G(γ) Δ^{H,2}_G(γ)` (HH 3.3). -/
def inductionTransferFactor (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E)
    (e₀ : E) (γ : GeneralLinear m E) : ℂ :=
  (inductionTransferFactorOne b γ : ℂ) * inductionTransferFactorTwo κ σ₀ d e₀ γ

end TransferFactor

section KappaOrbitalIntegral

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}

open Classical in
/-- Henniart–Herb's `κ`-orbital integral (HH 3.4): for `γ ∈ GL_n(F)` such that `κ ∘ det` is
trivial on the centralizer `G_γ` of `γ`, `Λ^G_κ(φ, γ) = ∫_{G_γ \ G} φ(g⁻¹ γ g) κ(det g) dν(g)`
(`weightedOrbitalIntegral` for the character `κ ∘ det`); otherwise `0`. The measure `ν` on
`G_γ \ G` is supplied. -/
def kappaOrbitalIntegral (κ : Fˣ →* Circle) (γ : GeneralLinear n F)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (φ : GeneralLinear n F → ℂ) : ℂ :=
  if h : ∀ c ∈ glCentralizer γ, (κ.comp GeneralLinear.determinant) c = 1 then
    weightedOrbitalIntegral (κ.comp GeneralLinear.determinant) γ h ν φ
  else 0

end KappaOrbitalIntegral

section Matching

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {d m : ℕ}
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

/-- Henniart–Herb's matching condition (HH 3.6) at one `γ ∈ H = GL_m(E)`, for the measures
`μG` on `G = GL_{md}(F)` and `μH` on `H`: for all right Haar measures `μTH` on the centralizer
`H_γ` and `μTG` on the centralizer `G_γ` of the image of `γ` that are the same measure on `G`
(HH 3.6, Remark 1: one measure on the common centralizer), and all quotient measures `νH`,
`νG` compatible with `μH / μTH` and `μG / μTG`,
`Δ^H_G(γ) Λ^G_κ(φ, γ) = Λ^H(f, γ)`. -/
def KappaMatchAt (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E) (e₀ : E)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ) (γ : GeneralLinear m E) :
    Prop :=
  ∀ (μTH : Measure (glCentralizer γ)) [μTH.IsHaarMeasure] [μTH.IsMulRightInvariant]
    (μTG : Measure (glCentralizer (restrictionEmbedding b m γ))) [μTG.IsHaarMeasure]
    [μTG.IsMulRightInvariant]
    (νH : Measure (LeftQuotient (glCentralizer γ)))
    (νG : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b m γ)))),
    IsCompatible (glCentralizer γ) μH μTH νH →
    IsCompatible (glCentralizer (restrictionEmbedding b m γ)) μG μTG νG →
    Measure.map (fun t : glCentralizer γ => restrictionEmbedding b m (t : GeneralLinear m E))
        μTH =
      Measure.map
        (fun t : glCentralizer (restrictionEmbedding b m γ) => (t : GeneralLinear (m * d) F))
        μTG →
    inductionTransferFactor b κ σ₀ e₀ γ *
        kappaOrbitalIntegral κ (restrictionEmbedding b m γ) νG φ =
      orbitalIntegral γ νH f

/-- Henniart–Herb's "`φ` and `f` have matching orbital integrals" (HH 3.6, Definition):
`KappaMatchAt` holds at every `γ ∈ H` whose image in `G` is regular semisimple, that is, at
every `γ ∈ H ∩ G'`. -/
def AreKappaMatching (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E) (e₀ : E)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ) : Prop :=
  ∀ γ : GeneralLinear m E, IsRegularSemisimple (restrictionEmbedding b m γ) →
    KappaMatchAt b κ σ₀ e₀ μG μH φ f γ

/-- The condition of Henniart–Herb, Theorem 3.8 (ii), on `f : H → ℂ`: for every `x ∈ G` and
all `γ, γ' ∈ H` such that the image of `γ` in `G` is regular semisimple and the image of `γ'`
is `x⁻¹ γ x`,
`Λ^H(f, γ') = Δ^H_G(γ') Δ^H_G(γ)⁻¹ κ(det x)⁻¹ Λ^H(f, γ)`,
for all right Haar measures `μT` on `H_γ` and `μT'` on `H_{γ'}` such that `μT'` is the image of
`μT` under `t ↦ x⁻¹ t x` (both read in `G`), and all quotient measures compatible with
`μH / μT` and `μH / μT'`. HH 3.8 shows that it is necessary for `f` to have a matching `φ`. -/
def IsKappaTransferCompatible (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle)
    (σ₀ : E ≃ₐ[F] E) (e₀ : E) (μH : Measure (GeneralLinear m E))
    (f : GeneralLinear m E → ℂ) : Prop :=
  ∀ (x : GeneralLinear (m * d) F) (γ γ' : GeneralLinear m E),
    IsRegularSemisimple (restrictionEmbedding b m γ) →
    restrictionEmbedding b m γ' = x⁻¹ * restrictionEmbedding b m γ * x →
    ∀ (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
      (μT' : Measure (glCentralizer γ')) [μT'.IsHaarMeasure] [μT'.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (glCentralizer γ)))
      (ν' : Measure (LeftQuotient (glCentralizer γ'))),
      IsCompatible (glCentralizer γ) μH μT ν →
      IsCompatible (glCentralizer γ') μH μT' ν' →
      Measure.map
          (fun t : glCentralizer γ' => restrictionEmbedding b m (t : GeneralLinear m E)) μT' =
        Measure.map
          (fun t : glCentralizer γ =>
            x⁻¹ * restrictionEmbedding b m (t : GeneralLinear m E) * x) μT →
      orbitalIntegral γ' ν' f =
        inductionTransferFactor b κ σ₀ e₀ γ' * (inductionTransferFactor b κ σ₀ e₀ γ)⁻¹ *
          ((κ (GeneralLinear.determinant x) : Circle) : ℂ)⁻¹ * orbitalIntegral γ ν f

end Matching

end Langlands.BaseChange
