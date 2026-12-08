import Langlands.AbelianScheme.GeometricEndomorphismTraceComparisonProof
import Langlands.AbelianScheme.PrimeTraceBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzTateScalarSplit
import Langlands.Shimura.PEL.HarrisTaylorLieCondition
import Langlands.Shimura.Unitary.PadicRegularRepresentation

/-!
# The regular prime-adic Tate representation in the Harris moduli problem
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Module
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Langlands.AbelianScheme KottwitzUnramified KottwitzUnramified.PadicCharts
  CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

universe u

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Ring A] [Algebra ℚ A]
  {S : Scheme.{u}} (X : AbelianScheme S) (T : Over S) (i : A →ₐ[ℚ] End0 X)

local notation "V" => Tate.PrimeAdic.Rational X T p

/-- The prime-adic action with the completion as the first tensor factor. -/
def leftPrimeTateAlgebraAction : (ℚ_[p] ⊗[ℚ] A) →ₐ[ℚ_[p]] Module.End ℚ_[p] V where
  toRingHom := (primeTateAlgebraAction p A X T i).toRingHom.comp
    (Algebra.TensorProduct.comm ℚ ℚ_[p] A).toRingHom
  commutes' x := by
    change primeTateAlgebraAction p A X T i ((1 : A) ⊗ₜ[ℚ] x) = _
    apply LinearMap.ext
    intro z
    calc
      _ = Tate.PrimeAdic.rationalEndAction T p X (i 1) (x • z) :=
        primeTateAlgebraAction_tmul p A X T i 1 x z
      _ = _ := by simp only [map_one, Module.End.one_apply, Module.algebraMap_end_apply]

theorem leftPrimeTateAlgebraAction_one_tmul (a : A) :
    leftPrimeTateAlgebraAction (p := p) X T i ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) =
      Tate.PrimeAdic.rationalEndAction T p X (i a) := by
  change primeTateAlgebraAction p A X T i (a ⊗ₜ[ℚ] (1 : ℚ_[p])) = _
  apply LinearMap.ext
  intro z
  change _ = Tate.PrimeAdic.rationalHomMap T p (i a).asHom z
  simpa only [one_smul] using primeTateAlgebraAction_tmul p A X T i a 1 z

theorem leftPrimeTateAlgebraAction_swap (a : A ⊗[ℚ] ℚ_[p]) :
    leftPrimeTateAlgebraAction (p := p) X T i ((Algebra.TensorProduct.comm ℚ A ℚ_[p]) a) =
      primeTateAlgebraAction p A X T i a :=
  congrArg (primeTateAlgebraAction p A X T i)
    ((Algebra.TensorProduct.comm ℚ A ℚ_[p]).symm_apply_apply a)

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [Algebra E K] [IsScalarTower ℚ E K] [Algebra.IsQuadraticExtension E K]
  [Algebra K A] [IsScalarTower ℚ K A] {n : ℕ}

set_option maxHeartbeats 650000 in
/-- The prime Tate module at a geometric point of characteristic zero is
the regular module under the Harris dimension condition. -/
def harrisRegularPrimeTateEquiv (φ : PlaceCharts K A (rationalPrimePlace p) n) (i₀ : Fin n)
    (hdim : X.HasRelativeDimension (Module.finrank ℚ E * n ^ 2))
    (hp : IsUnit (p : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Spec (.of Ω) ⟶ S) :
    {e : (ℚ_[p] ⊗[ℚ] A) ≃ₗ[ℚ_[p]] Tate.PrimeAdic.Rational X (Over.mk s) p //
      ∀ a x : ℚ_[p] ⊗[ℚ] A, e (a * x) = leftPrimeTateAlgebraAction X (Over.mk s) i a (e x)} := by
  obtain ⟨_, hfinite, hrank⟩ := Tate.PrimeAdic.geometricPrimeAdicRank S X _ hdim p hp Ω s
  letI := hfinite
  let Y := (baseChange s).obj X
  let ρ := leftPrimeTateAlgebraAction (p := p) X (Over.mk s) i
  let ic := i.comp (IsScalarTower.toAlgHom ℚ K A)
  let r := rationalBaseChangeEnd s X
  let t := (geometricEndomorphismTrace Y).comp (r.comp ic).toLinearMap
  have hr : ((Over.map s).obj (Over.mk (𝟙 (Spec (.of Ω))))) = Over.mk s := by
    change Over.mk ((𝟙 (Spec (.of Ω))) ≫ s) = Over.mk s
    rw [Category.id_comp]
  have htrace (a : K) :
      LinearMap.trace ℚ_[p] (Tate.PrimeAdic.Rational X (Over.mk s) p)
        (ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] algebraMap K A a)) = algebraMap ℚ ℚ_[p] (t a) := by
    change LinearMap.trace ℚ_[p] (Tate.PrimeAdic.Rational X (Over.mk s) p)
        (leftPrimeTateAlgebraAction X (Over.mk s) i ((1 : ℚ_[p]) ⊗ₜ[ℚ] algebraMap K A a)) = _
    rw [leftPrimeTateAlgebraAction_one_tmul]
    change primeEndomorphismTraceAt X (Over.mk s) p (ic a) =
      algebraMap ℚ ℚ_[p] (geometricEndomorphismTrace Y (r (ic a)))
    have h := primeEndomorphismTraceAt_baseChange s X (Over.mk (𝟙 (Spec (.of Ω)))) p (ic a)
    rw [hr] at h
    exact h.symm.trans ((geometricEndomorphismTraceComparison Ω Y p).2.2 (r (ic a))).symm
  have htotal : Module.finrank ℚ_[p] (Tate.PrimeAdic.Rational X (Over.mk s) p) =
      Module.finrank ℚ K * n ^ 2 := by
    rw [hrank, ← Module.finrank_mul_finrank ℚ E K, Algebra.IsQuadraticExtension.finrank_eq_two E K]
    ring
  exact padicRegularRepresentationEquiv φ i₀ ρ t htrace htotal

end Langlands.Shimura.PEL
