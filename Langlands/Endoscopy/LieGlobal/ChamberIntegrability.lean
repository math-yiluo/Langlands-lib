import Langlands.Endoscopy.LieGlobal.LieTheta
import Langlands.Global.AdelicReductiveFiniteVolumeStatement
import Langlands.Automorphic.CuspidalL2.Basics

/-! # Integrability from simple-root coverage on a Siegel set -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme Automorphic.CuspidalWhittaker

universe u v

/-- The logarithm of the positive root with coefficients `m` at the
simple-root logarithms `h`. The zero weight uses the zero coefficient tuple. -/
def rootLog {Δ : Type v} [Fintype Δ] (m : Δ → ℕ) (h : Δ → ℝ) : ℝ :=
  ∑ α, (m α : ℝ) * h α

/-- Representatives with a diagonal action followed by a compact factor.
Each contributing vector has a nonzero expanding root coordinate involving
each specified simple root, in the sense of §10.8 (2). -/
def HasRootChamberCover {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {n : ℕ} (c : Lie.FiniteCoordinates G n)
    (f : Additive (lieKernel G (Adeles k)) → ℂ)
    {Δ : Type v} [Fintype Δ] (m : Fin n → Δ → ℕ) : Prop :=
  ∃ (B : ℝ) (Q : Set (AdelicGL k n)), 0 ≤ B ∧ IsCompact Q ∧
    ∀ z : NormOneRationalQuotient k G, ∃ (g : normOneSubgroup k G)
      (h : Δ → ℝ) (x : Fin n → ℝ) (q : AdelicGL k n),
      LeftCosetSpace.mk (rationalNormOneSubgroup k G) g = z ∧
      q ∈ Q ∧ adjointRowMatrix c g.val⁻¹ = AdelicGL.ofInfinite k n (torInf k n x) * q ∧
      (∀ α, -B ≤ h α) ∧
      (∀ i, x i = rootLog (m i) h ∨ x i = -rootLog (m i) h) ∧
      ∀ X, conjugateValue g.val⁻¹ f X ≠ 0 → ∀ α, ∃ i,
        lieRow c (.of k k) X 0 i ≠ 0 ∧ 0 < m i α ∧ x i = rootLog (m i) h

/-- Simple-root coverage of the contributing rows yields a uniform bound
and absolute integrability on the norm-one rational quotient. -/
def ChamberIntegrabilityStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ {n : ℕ} (c : Lie.FiniteCoordinates G n)
      {f : Additive (lieKernel G (Adeles k)) → ℂ}, IsLieSchwartz c f →
    ∀ {Δ : Type v} [Fintype Δ] (m : Fin n → Δ → ℕ), HasRootChamberCover c f m →
      (∃ M : ℝ, ∀ z, lieThetaAbs f z ≤ M) ∧
      Integrable (lieThetaAbs f) (normOneRationalQuotientHaarMeasure k G) ∧
      Integrable (lieTheta f) (normOneRationalQuotientHaarMeasure k G)

end Langlands.Endoscopy.LieGlobal
