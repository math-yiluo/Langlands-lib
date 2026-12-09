import Langlands.AbelianScheme.Tate.GeometricTraceRationality
import Langlands.Shimura.PEL.HarrisKottwitzRegularPrimeTate

/-!
# The regular prime-adic Tate representation at geometric points of every characteristic
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Module
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Langlands.AbelianScheme KottwitzUnramified KottwitzUnramified.PadicCharts
  CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

universe u

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Ring A] [Algebra ℚ A]
  {S : Scheme.{u}} (X : AbelianScheme S) (i : A →ₐ[ℚ] End0 X)

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [Algebra E K] [IsScalarTower ℚ E K] [Algebra.IsQuadraticExtension E K]
  [Algebra K A] [IsScalarTower ℚ K A] {n : ℕ}

set_option maxHeartbeats 650000 in
/-- The rational prime Tate module at a geometric point of any characteristic, at a prime
invertible on the base, is the regular module of `ℚ_[p] ⊗ A` under the Harris dimension
condition. -/
def harrisRegularTateEquiv (φ : PlaceCharts K A (rationalPrimePlace p) n) (i₀ : Fin n)
    (hdim : X.HasRelativeDimension (Module.finrank ℚ E * n ^ 2))
    (hp : IsUnit (p : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    {e : (ℚ_[p] ⊗[ℚ] A) ≃ₗ[ℚ_[p]] Tate.PrimeAdic.Rational X (Over.mk s) p //
      ∀ a x : ℚ_[p] ⊗[ℚ] A, e (a * x) = leftPrimeTateAlgebraAction X (Over.mk s) i a (e x)} := by
  obtain ⟨_, hfinite, hrank⟩ := Tate.PrimeAdic.geometricPrimeAdicRank S X _ hdim p hp Ω s
  letI := hfinite
  let ρ := leftPrimeTateAlgebraAction (p := p) X (Over.mk s) i
  let ic := i.comp (IsScalarTower.toAlgHom ℚ K A)
  let τ : K →ₗ[ℚ] ℚ_[p] := (primeEndomorphismTraceAt X (Over.mk s) p).comp ic.toLinearMap
  have hτ (a : K) : τ a ∈ (algebraMap ℚ ℚ_[p]).range :=
    primeEndomorphismTraceAt_mem_range X hdim s p hp (ic a)
  let t := ratLift τ hτ
  have htrace (a : K) :
      LinearMap.trace ℚ_[p] (Tate.PrimeAdic.Rational X (Over.mk s) p)
        (ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] algebraMap K A a)) = algebraMap ℚ ℚ_[p] (t a) := by
    change LinearMap.trace ℚ_[p] (Tate.PrimeAdic.Rational X (Over.mk s) p)
        (leftPrimeTateAlgebraAction X (Over.mk s) i ((1 : ℚ_[p]) ⊗ₜ[ℚ] algebraMap K A a)) = _
    rw [leftPrimeTateAlgebraAction_one_tmul, algebraMap_ratLift]
    rfl
  have htotal : Module.finrank ℚ_[p] (Tate.PrimeAdic.Rational X (Over.mk s) p) =
      Module.finrank ℚ K * n ^ 2 := by
    rw [hrank, ← Module.finrank_mul_finrank ℚ E K, Algebra.IsQuadraticExtension.finrank_eq_two E K]
    ring
  exact padicRegularRepresentationEquiv φ i₀ ρ t htrace htotal

end Langlands.Shimura.PEL
