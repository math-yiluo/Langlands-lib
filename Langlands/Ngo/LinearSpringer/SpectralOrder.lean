import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Monogenic spectral orders on the disc -/

noncomputable section

namespace Langlands.Ngo.LinearSpringer

open scoped TensorProduct

universe u

variable {K : Type u} [Field K] (P : Polynomial (PowerSeries K))

/-- The spectral order before extension of scalars. -/
abbrev B := AdjoinRoot P

/-- The polynomial on the punctured disc. -/
abbrev genericPolynomial := P.map (algebraMap (PowerSeries K) (LaurentSeries K))

/-- The spectral algebra on the punctured disc. -/
abbrev E := AdjoinRoot (genericPolynomial P)

/-- Extension of coefficients carrying the distinguished root to the distinguished root. -/
def orderMap : B P →ₐ[PowerSeries K] E P :=
  AdjoinRoot.mapAlgHom (Algebra.ofId (PowerSeries K) (LaurentSeries K)) P
    (genericPolynomial P) dvd_rfl

/-- The ring of integers in the spectral algebra. -/
abbrev normalization := integralClosure (PowerSeries K) (E P)

/-- The natural map of the order into the ring of integers. -/
def orderToNormalization (hP : P.Monic) : B P →ₐ[PowerSeries K] normalization P :=
  (orderMap P).codRestrict (normalization P) fun x ↦ by
    let := hP.finite_adjoinRoot
    exact (Algebra.IsIntegral.isIntegral x).map (orderMap P)

/-- The quotient of lattices used in Serre's δ invariant. -/
abbrev normalizationQuotient (hP : P.Monic) :=
  (normalization P) ⧸ LinearMap.range (orderToNormalization P hP).toLinearMap

/-- Restrict the scalars on the ring of integers along constant power series. -/
instance normalizationModule : Module K (normalization P) :=
  Module.compHom (normalization P) (algebraMap K (PowerSeries K))

instance normalizationTower : IsScalarTower K (PowerSeries K) (normalization P) :=
  IsScalarTower.of_compHom K (PowerSeries K) (normalization P)

/-- Serre's δ invariant on the geometric disc. -/
def delta (hP : P.Monic) := Module.finrank K (normalizationQuotient P hP)

/-- The canonical index set for the valuations of the normalization. -/
abbrev Branch := ConnectedComponents (PrimeSpectrum (normalization P))

/-- Generic fibre, finite freeness, embedding and characterization of the normalization.
Separability is imposed only on the generic fibre. -/
def SpectralOrderStatement : Prop :=
  ∀ {k : Type u} [Field k] (f : Polynomial (PowerSeries k)) (hf : f.Monic),
    0 < f.natDegree → (genericPolynomial f).Separable →
    Module.Finite (PowerSeries k) (B f) ∧ Module.Free (PowerSeries k) (B f) ∧
    Module.finrank (PowerSeries k) (B f) = f.natDegree ∧
    Function.Injective (orderMap f) ∧
    (∃ e : LaurentSeries k ⊗[PowerSeries k] B f ≃ₐ[LaurentSeries k] E f,
      ∀ b, e (1 ⊗ₜ[PowerSeries k] b) = orderMap f b) ∧
    Module.finrank (LaurentSeries k) (E f) = f.natDegree ∧
    Algebra.Etale (LaurentSeries k) (E f) ∧
    Function.Injective (orderToNormalization f hf) ∧
    (letI := (orderMap f).toAlgebra
     ∀ x : E f, x ∈ normalization f ↔ IsIntegral (B f) x)

end Langlands.Ngo.LinearSpringer
