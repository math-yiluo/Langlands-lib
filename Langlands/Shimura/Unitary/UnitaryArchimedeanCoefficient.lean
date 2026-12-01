import Langlands.Shimura.Unitary.UnitaryLocalPoints
import Langlands.Shimura.Unitary.HarrisLevels
import Langlands.Automorphic.RegularAlgebraicArithmeticTransport
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement

/-!
# The archimedean coefficient systems of the unitary group of a Harris datum

Let `σ = harrisArchimedeanInvolution n I d` be the involution `X ↦ (J_i X_i^* J_i)_i` of
`∏_{i ∈ I} M_n(ℂ)`, with `J_d = diag(1, …, 1, -1)` at the distinguished index `d` and `J_i = 1`
elsewhere. Its unitary group `σ.unitary = ∏_i U(p_i, q_i)` is the Library's matrix model of the
real points of the unitary group `G₀` of a Harris datum (`unitaryArchimedeanChartEquiv`). The
map `X ⊗ z ↦ z X` identifies the complexification of its Lie algebra
`𝔤₀ = {X | X + σ(X) = 0}` with `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` (`HarrisUnitaryLieAlgebra n I`).

This file defines:

* `HarrisUnitaryLieAlgebra n I`, the complex Lie algebra `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`, and its real form
  `harrisUnitaryRealForm n I d`;
* `IsHarrisUnitaryTangent`: a curve in `σ.unitary` through `1` whose matrix entries have the
  entries of `X` as derivatives at `0`;
* `IsHarrisUnitaryDifferential ξK ξ`: the representation `ξ` of the Lie algebra is the
  differential of the representation `ξK` of the group;
* `IsHarrisUnitaryHighestWeight ξ κ`: `ξ` has a highest weight vector of weight `κ` for the
  upper triangular Borel subalgebra;
* `ArchimedeanGL.embeddingIndexOf`: the Library's embedding index of a complex embedding;
* `clozelCoefficientWeight Φ wt` and `HarrisSignatureCharts.IsClozelCoefficient C wt ξK ξ`:
  the coefficient system of Clozel (1991), §3.3 and Lemma 3.9, attached to a highest weight
  `wt` of `GL_n` over the CM field, the irreducible finite-dimensional representation of
  `∏_τ U(p_τ, q_τ)` whose factor at the real place `τ` has highest weight
  `(-wt_{Φ τ}(n - 1), …, -wt_{Φ τ}(0))`, with `wt` taken at the embedding `Φ τ` of the CM field
  through which the chart of `C` at `τ` is complex linear;
* `CentralSimpleUnitaryData.unitaryArchimedeanCoefficient`: such a representation read on the
  archimedean points of `G₀` through the charts of `C`.

See `UnitaryArchimedeanCoefficient.md`.
-/

noncomputable section

open CategoryTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w x uW

namespace Langlands.Global.ArchimedeanGL

open NumberField NumberField.InfinitePlace

variable (K : Type u) [Field K] [NumberField K]

/-- The embedding index of a complex embedding `φ` of `K`: the real place of `φ` if `φ` is
real, and otherwise the complex place `w` of `φ` with the coordinate `false` when `φ` is the
chosen embedding of `w` and `true` when `φ` is its conjugate. -/
def embeddingIndexOf (φ : K →+* ℂ) : EmbeddingIndex K :=
  if h : IsReal (InfinitePlace.mk φ) then .inl ⟨InfinitePlace.mk φ, h⟩
  else .inr (⟨InfinitePlace.mk φ, not_isReal_iff_isComplex.mp h⟩,
    decide ((InfinitePlace.mk φ).embedding ≠ φ))

omit [NumberField K] in
/-- The embedding read off by `embeddingIndexOf φ` is `φ`. -/
theorem indexEmbedding_embeddingIndexOf (φ : K →+* ℂ) :
    ArchimedeanLieTransport.indexEmbedding K (embeddingIndexOf K φ) = φ := by
  unfold embeddingIndexOf
  split_ifs with h
  · exact embedding_mk_eq_of_isReal (isReal_mk_iff.mp h)
  · by_cases he : (InfinitePlace.mk φ).embedding = φ
    · have hd : decide ((InfinitePlace.mk φ).embedding ≠ φ) = false :=
        decide_eq_false (not_not.mpr he)
      rw [hd]
      exact he
    · have hd : decide ((InfinitePlace.mk φ).embedding ≠ φ) = true := decide_eq_true he
      rw [hd]
      change ComplexEmbedding.conjugate (InfinitePlace.mk φ).embedding = φ
      rcases embedding_mk_eq φ with h' | h'
      · exact absurd h' he
      · rw [h']
        exact ComplexEmbedding.involutive_conjugate (K := K) φ

omit [NumberField K] in
/-- `embeddingIndexOf` is injective. -/
theorem embeddingIndexOf_injective : Function.Injective (embeddingIndexOf K) := by
  intro φ ψ h
  rw [← indexEmbedding_embeddingIndexOf K φ, ← indexEmbedding_embeddingIndexOf K ψ, h]

end Langlands.Global.ArchimedeanGL

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## The complexified Lie algebra `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` -/

/-- The complex Lie algebra `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`, with the commutator bracket of the product
algebra. It is the complexification of the Lie algebra of the unitary group of
`harrisArchimedeanInvolution n I d`, for every `d`. -/
def HarrisUnitaryLieAlgebra (n : ℕ) (I : Type v) : Type v :=
  I → Matrix (Fin n) (Fin n) ℂ

namespace HarrisUnitaryLieAlgebra

variable {n : ℕ} {I : Type v}

instance : Ring (HarrisUnitaryLieAlgebra n I) :=
  inferInstanceAs (Ring (I → Matrix (Fin n) (Fin n) ℂ))

instance : Algebra ℂ (HarrisUnitaryLieAlgebra n I) :=
  inferInstanceAs (Algebra ℂ (I → Matrix (Fin n) (Fin n) ℂ))

instance : LieRing (HarrisUnitaryLieAlgebra n I) := LieRing.ofAssociativeRing

instance : LieAlgebra ℂ (HarrisUnitaryLieAlgebra n I) := LieAlgebra.ofAssociativeAlgebra

/-- The element of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` with components `X i`. -/
def mk (X : I → Matrix (Fin n) (Fin n) ℂ) : HarrisUnitaryLieAlgebra n I := X

/-- The family of matrices of an element of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. -/
def matrices (X : HarrisUnitaryLieAlgebra n I) : I → Matrix (Fin n) (Fin n) ℂ := X

@[simp] theorem matrices_mk (X : I → Matrix (Fin n) (Fin n) ℂ) : (mk X).matrices = X := rfl

@[simp] theorem mk_matrices (X : HarrisUnitaryLieAlgebra n I) : mk X.matrices = X := rfl

@[ext] theorem ext {X Y : HarrisUnitaryLieAlgebra n I} (h : X.matrices = Y.matrices) :
    X = Y := h

@[simp] theorem matrices_add (X Y : HarrisUnitaryLieAlgebra n I) :
    (X + Y).matrices = X.matrices + Y.matrices := rfl

@[simp] theorem matrices_smul (c : ℂ) (X : HarrisUnitaryLieAlgebra n I) :
    (c • X).matrices = c • X.matrices := rfl

@[simp] theorem matrices_mul (X Y : HarrisUnitaryLieAlgebra n I) :
    (X * Y).matrices = X.matrices * Y.matrices := rfl

theorem lie_def (X Y : HarrisUnitaryLieAlgebra n I) : ⁅X, Y⁆ = X * Y - Y * X := rfl

@[simp] theorem matrices_lie (X Y : HarrisUnitaryLieAlgebra n I) :
    (⁅X, Y⁆).matrices = X.matrices * Y.matrices - Y.matrices * X.matrices := rfl

end HarrisUnitaryLieAlgebra

variable (n : ℕ) (I : Type v) [DecidableEq I] (d : I)

/-- The real form `𝔤₀ = {X | X + σ(X) = 0}` of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`, for
`σ = harrisArchimedeanInvolution n I d`: the Lie algebra `∏_i 𝔲(p_i, q_i)` of the unitary
group `σ.unitary`, where `X_i + J_i X_i^* J_i = 0` at every index. -/
def harrisUnitaryRealForm : Set (HarrisUnitaryLieAlgebra n I) :=
  {X | X.matrices + harrisArchimedeanInvolution n I d X.matrices = 0}

variable {n I d}

/-! ## Tangent curves and differentials -/

/-- `γ` is a curve in the unitary group of `harrisArchimedeanInvolution n I d` through `1`
with tangent vector `X` at `0`: `γ(0) = 1`, and each matrix entry of `γ(t)` has derivative the
corresponding entry of `X` at `t = 0`. -/
def IsHarrisUnitaryTangent (γ : ℝ → (harrisArchimedeanInvolution n I d).unitary)
    (X : HarrisUnitaryLieAlgebra n I) : Prop :=
  γ 0 = 1 ∧ ∀ (i : I) (a b : Fin n), HasDerivAt
    (fun t => (((γ t : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) i a b))
    (X.matrices i a b) 0

/-- `ξ` is the differential of the representation `ξK` of the unitary group of
`harrisArchimedeanInvolution n I d`: along every curve `γ` through `1` with tangent vector
`X`, every matrix coefficient `t ↦ ℓ(ξK(γ(t)) w)` has derivative `ℓ(ξ(X) w)` at `0`. -/
def IsHarrisUnitaryDifferential {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W)
    (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W) : Prop :=
  ∀ (γ : ℝ → (harrisArchimedeanInvolution n I d).unitary) (X : HarrisUnitaryLieAlgebra n I),
    IsHarrisUnitaryTangent γ X →
    ∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (ξK (γ t) w)) (ℓ (ξ X w)) 0

/-! ## Highest weights -/

/-- The representation `ξ` of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` has a highest weight vector of weight
`κ : I → Fin n → ℤ` for the Borel subalgebra of upper triangular matrices: a nonzero `w`
killed by every `X` whose components are strictly upper triangular, on which every `X` with
diagonal components acts by the scalar `∑_i ∑_k κ_i(k) X_i(k, k)`. -/
def IsHarrisUnitaryHighestWeight [Fintype I] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W) (κ : I → Fin n → ℤ) : Prop :=
  ∃ w : W, w ≠ 0 ∧
    (∀ X : HarrisUnitaryLieAlgebra n I, (∀ (i : I) (a b : Fin n), b ≤ a → X.matrices i a b = 0) →
      ξ X w = 0) ∧
    ∀ X : HarrisUnitaryLieAlgebra n I, (∀ (i : I) (a b : Fin n), a ≠ b → X.matrices i a b = 0) →
      ξ X w = (∑ i, ∑ k, (κ i k : ℂ) * X.matrices i k k) • w

/-! ## Clozel's coefficient system -/

open Langlands.Global.ArchimedeanGL

section Weight

variable {E : Type u} {K : Type w} [Field E] [Field K] [NumberField K] {m : ℕ}

/-- The highest weight of Clozel's coefficient system attached to a highest weight
`wt : EmbeddingIndex K → Fin m → ℤ` of `GL_m` over `K` and a family `Φ` of complex embeddings
of `K` indexed by the real embeddings of `E`: at `τ`, the weight
`-w₀ wt_{Φ τ} = (-wt_{Φ τ}(m - 1), …, -wt_{Φ τ}(0))`, with `wt_{Φ τ}` the weight at the
embedding index of `Φ τ`. -/
def clozelCoefficientWeight (Φ : (E →+* ℝ) → (K →+* ℂ)) (wt : EmbeddingIndex K → Fin m → ℤ) :
    (E →+* ℝ) → Fin m → ℤ :=
  fun τ k => -wt (embeddingIndexOf K (Φ τ)) k.rev

omit [NumberField K] in
/-- A strictly decreasing weight gives a strictly decreasing coefficient weight. -/
theorem clozelCoefficientWeight_strictAnti (Φ : (E →+* ℝ) → (K →+* ℂ))
    {wt : EmbeddingIndex K → Fin m → ℤ} (hwt : ∀ j, StrictAnti (wt j)) (τ : E →+* ℝ) :
    StrictAnti (clozelCoefficientWeight Φ wt τ) := by
  intro a b hab
  have h := hwt (embeddingIndexOf K (Φ τ)) (Fin.rev_lt_rev.mpr hab)
  simp only [clozelCoefficientWeight]
  omega

end Weight

namespace HarrisSignatureCharts

open NumberField _root_.Algebra

variable {E : Type u} {K : Type w} {A : Type x}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  {σ : SecondKindInvolution E K A} {n : ℕ} {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts σ n Φ)

/-- **Clozel's coefficient system** (Clozel 1991, §3.3, Lemmas 3.8 and 3.9) for the charts `C`
and a highest weight `wt : EmbeddingIndex K → Fin n → ℤ` of `GL_n` over `K`: `ξK` is a
representation of the unitary group `∏_τ U(p_τ, q_τ)` of the charts on the finite-dimensional
space `W`, with differential `ξ`, and `ξ` is an irreducible representation of `∏_τ 𝔤𝔩_n(ℂ)`
with highest weight `clozelCoefficientWeight Φ wt`: its factor at the real place `τ` has highest
weight `(-wt_{Φ τ}(n - 1), …, -wt_{Φ τ}(0))`, the contragredient of the irreducible
representation of highest weight `wt_{Φ τ}`, where `Φ τ` is the embedding through which the
chart `C.equiv τ` is complex linear. -/
def IsClozelCoefficient (wt : EmbeddingIndex K → Fin n → ℤ) {W : Type uW} [AddCommGroup W]
    [Module ℂ W] (ξK : Representation ℂ (harrisArchimedeanInvolution n (E →+* ℝ)
      C.distinguished).unitary W)
    (ξ : HarrisUnitaryLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W) : Prop :=
  FiniteDimensional ℂ W ∧ Archimedean.IsIrreducibleLieRepresentation ξ ∧
    IsHarrisUnitaryHighestWeight ξ (clozelCoefficientWeight Φ wt) ∧
    IsHarrisUnitaryDifferential ξK ξ

end HarrisSignatureCharts

namespace CentralSimpleUnitaryData

open Langlands.Global

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- A representation `ξK` of the matrix model `∏_τ U(p_τ, q_τ)` read on the points of
`G₀ = D.rationalUnitaryGroupScheme` at the archimedean place of `ℚ`, through the charts of `C`
(`unitaryArchimedeanChartEquiv`). For `ξK` as in `IsClozelCoefficient`, this is Clozel's
coefficient system as a representation of `G₀(ℝ)`. -/
def unitaryArchimedeanCoefficient {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ξK : Representation ℂ (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary W) :
    Representation ℂ
      (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace)) W :=
  ξK.comp (D.unitaryArchimedeanChartEquiv C).toMonoidHom

@[simp] theorem unitaryArchimedeanCoefficient_apply {W : Type uW} [AddCommGroup W]
    [Module ℂ W]
    (ξK : Representation ℂ (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary W)
    (g : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace)) :
    D.unitaryArchimedeanCoefficient C ξK g = ξK (D.unitaryArchimedeanChartEquiv C g) := rfl

end CentralSimpleUnitaryData

end Langlands.Shimura
