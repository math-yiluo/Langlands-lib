import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.Unitary.KottwitzGoodPrimesFactorization
import Langlands.BaseChange.OrbitalIntegral

/-! # The geometric side of the trace formula for the Harris similitude group

For the similitude group `G` of an involution `σ` of a finite-dimensional `ℚ`-algebra, the
quotient of `G(𝔸)` by the embedded positive real scalars is realized as `G₁ × G(𝔸_f)`, where
`G₁ ⊆ G(ℝ)` is the slice `|ν| = 1` of `Langlands.Shimura.KottwitzReal`. In the Harris CM setting
(a central simple algebra over a CM field with an involution of the second kind) these scalars
are `A_G(ℝ)⁰`, and the quotient is Kottwitz's `A_G(ℝ)⁰ \ G(𝔸)`. This module defines the rational
points in the quotient, the finite sum `∑_γ vol(Γ_γ \ C_γ) O_γ(f)` for a test function
`f = f_∞ ⊗ φ` with supplied representatives and measures, where `C_γ` is the centralizer of `γ`
in the quotient and `Γ_γ` its intersection with the image of `G(ℚ)`, the Haar normalization of
the quotient, and the finite-adelic test function of a Hecke element composed with a local
spherical function. Each term `vol(Γ_γ \ C_γ) O_γ(f)` does not depend on the measure chosen on
`C_γ`. In the Harris CM setting with `A` a division algebra, `G/A_G` is anisotropic, so the
centralizer `G_γ` of each `γ ∈ G(ℚ)` has `A_{G_γ} = A_G` and `C_γ` is identified with
`G_γ(𝔸)¹`; for its Tamagawa measure the volume is the Tamagawa number `τ(G_γ)`, and the sum is
the geometric side `∑_γ τ(G_γ) O_γ(f)` of Kottwitz's (4.1). Without these hypotheses the
volume can be infinite. See `HarrisKottwitzGeometricSide.md`.
-/

noncomputable section

open MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.Shimura.KottwitzReal

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

section Quotient

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The projection `G(ℝ) → G₁`, `g ↦ (scale g)⁻¹ g`, along the embedded positive real scalars
(which are `A_G(ℝ)⁰` in the Harris CM setting), as a group homomorphism. -/
def normalizedHom : σ.Points ℝ →* normOne σ :=
  (MonoidHom.snd _ _).comp (splitCentreEquiv σ).symm.toMonoidHom

@[simp] theorem normalizedHom_apply (g : σ.Points ℝ) : normalizedHom σ g = normalized σ g :=
  rfl

/-- The quotient of `G(𝔸)` by the embedded positive real scalars, realized as `G₁ × G(𝔸_f)`
(Kottwitz's `A_G(ℝ)⁰ \ G(𝔸)` in the Harris CM setting). -/
def QuotientPoints : Type := normOne σ × σ.FiniteAdelicPoints

instance : Group (QuotientPoints σ) := inferInstanceAs (Group (normOne σ × σ.FiniteAdelicPoints))

instance : TopologicalSpace (QuotientPoints σ) :=
  inferInstanceAs (TopologicalSpace (normOne σ × σ.FiniteAdelicPoints))

instance [Module.Finite ℚ A] : IsTopologicalGroup (QuotientPoints σ) :=
  inferInstanceAs (IsTopologicalGroup (normOne σ × σ.FiniteAdelicPoints))

/-- The Borel σ-algebra of `G₁ × G(𝔸_f)`. -/
instance : MeasurableSpace (QuotientPoints σ) := borel _

instance : BorelSpace (QuotientPoints σ) := ⟨rfl⟩

/-- The rational points `G(ℚ)` in the quotient `G₁ × G(𝔸_f)`: `γ ↦ (normalized γ_∞, γ_f)`. -/
def rationalPoint : σ.similitudes →* QuotientPoints σ :=
  ((normalizedHom σ).comp (σ.diagonalPoints ℝ)).prod σ.finiteAdelicDiagonal

/-- The image of `G(ℚ)` in the quotient `G₁ × G(𝔸_f)`. -/
def rationalSubgroup : Subgroup (QuotientPoints σ) := (rationalPoint σ).range

/-- The centralizer `C_γ` of the image of a rational point in the quotient `G₁ × G(𝔸_f)`. -/
abbrev centralizer (γ : σ.similitudes) : Subgroup (QuotientPoints σ) :=
  twistedCentralizer (MonoidHom.id (QuotientPoints σ)) (rationalPoint σ γ)

/-- The subgroup `Γ_γ` of `centralizer σ γ`: its intersection with the image of `G(ℚ)`.
Since `G(ℚ) → G(𝔸_f)` is injective, it is the image of the centralizer `G_γ(ℚ)`. -/
abbrev rationalCentralizer (γ : σ.similitudes) : Subgroup (centralizer σ γ) :=
  (rationalSubgroup σ).subgroupOf (centralizer σ γ)

/-- The function `w ↦ f_∞(scale(γ_∞) · w_∞) φ(w_f)` on `G₁ × G(𝔸_f)`. At `w = z⁻¹ γ z` it is
`(f_∞ ⊗ φ)(z⁻¹ γ z)` with `γ` in `G(ℝ) × G(𝔸_f)`, since the positive scalar `scale(γ_∞)` is
central. -/
def orbitTest (fInf : σ.Points ℝ → ℂ) (φ : σ.FiniteAdelicPoints → ℂ) (γ : σ.similitudes)
    (w : QuotientPoints σ) : ℂ :=
  fInf (scalarPoint σ (scale σ (σ.diagonalPoints ℝ γ)) * w.1.val) * φ w.2

/-- The measure `μ_H` on `G₁ × G(𝔸_f)` is the left and right invariant Haar measure that
is the product of `μ₁` on `G₁` and the Haar measure of `G(𝔸_f)` for which `K` has volume
one: `μ_H(B × K) = μ₁(B)` for every Borel set `B ⊆ G₁`. -/
structure IsProductHaar (μ₁ : Measure (normOne σ)) (K : Subgroup σ.FiniteAdelicPoints)
    (μH : Measure (QuotientPoints σ)) : Prop where
  isHaarMeasure : μH.IsHaarMeasure
  isMulRightInvariant : μH.IsMulRightInvariant
  rectangle (B : Set (normOne σ)) (hB : MeasurableSet B) :
    μH (B ×ˢ (K : Set σ.FiniteAdelicPoints)) = μ₁ B

variable [Module.Finite ℚ A]

/-- Representatives and measures for the geometric side of Kottwitz's (4.1) on the quotient
`G₁ × G(𝔸_f)` with the Haar measure `μH`, for the test function
`f_∞ ⊗ φ`, as in `Langlands.TraceFormula.GroupSchemeCompactQuotientTraceFormulaStatement`:
finitely many pairwise non-conjugate rational points covering every rational conjugacy class
whose orbit meets the support, a right-invariant Radon measure on each centralizer, and the
compatible quotient measures on `C_γ \ (G₁ × G(𝔸_f))` and on `Γ_γ \ C_γ`. -/
structure GeometricSide (μH : Measure (QuotientPoints σ)) (fInf : σ.Points ℝ → ℂ)
    (φ : σ.FiniteAdelicPoints → ℂ) where
  /-- The number of representatives. -/
  count : ℕ
  /-- The rational representatives. -/
  rep : Fin count → σ.similitudes
  distinct : ∀ i j, IsConj (rep i) (rep j) → i = j
  covers : ∀ γ : σ.similitudes,
    (∃ z : QuotientPoints σ, orbitTest σ fInf φ γ (z⁻¹ * rationalPoint σ γ * z) ≠ 0) →
      ∃ i, IsConj (rep i) γ
  /-- A right Haar measure on each centralizer. -/
  centralizerMeasure : ∀ i, Measure (centralizer σ (rep i))
  [rightInvariant : ∀ i, (centralizerMeasure i).IsMulRightInvariant]
  [finiteOnCompacts : ∀ i, IsFiniteMeasureOnCompacts (centralizerMeasure i)]
  [openPos : ∀ i, (centralizerMeasure i).IsOpenPosMeasure]
  /-- The quotient measure on `C_γ \ (G₁ × G(𝔸_f))`. -/
  quotientMeasure : ∀ i, Measure (LeftQuotient (centralizer σ (rep i)))
  /-- The quotient measure on `Γ_γ \ C_γ`. -/
  rationalQuotientMeasure : ∀ i, Measure (LeftQuotient (rationalCentralizer σ (rep i)))
  compatible : ∀ i,
    IsCompatible (centralizer σ (rep i)) μH (centralizerMeasure i) (quotientMeasure i)
  rationalCompatible : ∀ i,
    IsCompatible (rationalCentralizer σ (rep i)) (centralizerMeasure i) Measure.count
      (rationalQuotientMeasure i)

attribute [instance] GeometricSide.rightInvariant GeometricSide.finiteOnCompacts
  GeometricSide.openPos

variable {σ}

/-- The geometric side `∑_i vol(Γ_{γ_i} \ C_{γ_i}) O_{γ_i}(f_∞ ⊗ φ)`. The volume is the total
mass of the quotient measure on `Γ_{γ_i} \ C_{γ_i}` converted by `ENNReal.toReal` (so `0` if it
is infinite), and `O_{γ_i}` is the Bochner orbital integral `TraceFormula.orbitalIntegral` (so
`0` if the orbit function is not integrable). -/
def GeometricSide.value {μH : Measure (QuotientPoints σ)} {fInf : σ.Points ℝ → ℂ}
    {φ : σ.FiniteAdelicPoints → ℂ} (S : GeometricSide σ μH fInf φ) : ℂ :=
  ∑ i, ((S.rationalQuotientMeasure i Set.univ).toReal : ℂ) *
    orbitalIntegral (rationalPoint σ (S.rep i)) (S.quotientMeasure i)
      (orbitTest σ fInf φ (S.rep i))

end Quotient

section HeckeTest

open Langlands.Shimura.LevelHecke Langlands.Shimura.KottwitzUnramified

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A) [Module.Finite ℚ A]
variable (p₀ : ℕ) [Fact p₀.Prime]

/-- The function `x ↦ f(x_{p₀}) 1_{K^{p₀}}(x^{p₀})` on `G(𝔸_f) = G(ℚ_{p₀}) × G(𝔸_f^{p₀})` of a
rational `f ∈ H(G(ℚ_{p₀}), L_p)`. For the Haar measure giving `L_p × K^{p₀}` volume one it
acts on the vectors fixed by `L_p × K^{p₀}` as `f` acts through `G(ℚ_{p₀}) → G(𝔸_f)`. -/
def splitLocalTest
    {Lp : Subgroup (σ.Points (Langlands.Global.FiniteCompletion ℚ (rationalPrimePlace p₀)))}
    (Kaway : Subgroup (σ.PrimeToPoints p₀)) (f : LevelHeckeAlgebra ℚ Lp)
    (x : σ.FiniteAdelicPoints) : ℂ :=
  ((f.1 : _ ⧸ Lp →₀ ℚ) ((localSplit p₀ σ x).1 : _ ⧸ Lp) : ℂ) *
    Set.indicator (Kaway : Set (σ.PrimeToPoints p₀)) (fun _ => (1 : ℂ)) (localSplit p₀ σ x).2

variable {σ}

/-- The convolution `x ↦ ∑_{yK} h(yK) Φ(y⁻¹ x)` of a Hecke element `h ∈ H(G(𝔸_f), K)` over a
ring `R`, with values sent to `ℂ` by `ι`, and a function `Φ` on `G(𝔸_f)`. For the Haar measure
giving `K` volume one and a left `K`-invariant `Φ`, it is the convolution `h * Φ`. -/
def heckeConvolution {K : Subgroup σ.FiniteAdelicPoints} {R : Type*} [CommRing R]
    (ι : R →+* ℂ) (h : LevelHeckeAlgebra R K) (Φ : σ.FiniteAdelicPoints → ℂ)
    (x : σ.FiniteAdelicPoints) : ℂ :=
  (h.1 : σ.FiniteAdelicPoints ⧸ K →₀ R).sum fun q r => ι r * Φ ((Quotient.out q)⁻¹ * x)

end HeckeTest

end Langlands.Shimura.KottwitzGlobal
