import Langlands.Algebra.ParabolicCoinvariantAction
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.ParabolicCenterTransfer
import Langlands.Representation.RealReductive.RealParabolicCenterProjectionFinite
import Langlands.Representation.RealReductive.ZeroLeviCenterFiniteness

/-! # Center-finiteness of covariant Levi coefficients -/

open Langlands.Algebra.LieCentralRadical
open scoped ContDiff Manifold TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Smooth coefficients with the parabolic covariance and a source central
character are center-finite functions on the zero Levi. -/
def ParabolicCoefficientCenterFiniteStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := P.zeroLevi.expChartedSpace
  ∀ (hz : ZeroLeviLieAlgebraStatement.{u, v}) (ν : P.ComplexDual)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ), HasSpecifiedInfinitesimalCharacter R dV χ →
    ∀ L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ),
      (∀ y, ContMDiff 𝓘(ℝ, P.zeroLevi.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (L y)) →
      (∀ (X : P.zeroLevi.lieAlgebra) y m,
        HasDerivAt (fun t : ℝ => L y (m * P.zeroLevi.exp (t • X)))
          (L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap hz X) y) m) 0) →
      (∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical →
        ∀ y, L (dV ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0) →
      (∀ X : P.splitPart, ∀ y,
        L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) = (ν X + (P.rho X : ℂ)) • L y) →
      ∀ y, IsEnvelopingCenterFiniteFunction P.zeroLevi (L y)

set_option maxHeartbeats 800000 in
theorem parabolicCoefficientCenterFinite : ParabolicCoefficientCenterFiniteStatement.{u, v, w} P := by
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := P.zeroLevi.expChartedSpace
  intro hz ν V _ _ dV χ hχ L hSmooth hDeriv hN hSplit y
  let j := baseChangeHom (K := ℂ) (P.zeroLeviLieMap hz)
  let dM := dV.comp j
  have hDeriv' (X : P.zeroLevi.lieAlgebra) (a : V) (m : P.zeroLeviSubgroup) :
      L (dM ((1 : ℂ) ⊗ₜ[ℝ] X) a) m =
        deriv (fun s : ℝ => L a (m * P.zeroLevi.exp (s • X))) 0 :=
    (hDeriv X a m).deriv.symm
  have hstable (Z : P.zeroLevi.complexLieAlgebra) : L.ker ≤ L.ker.comap (dM Z) := by
    intro a ha
    change L (dM Z a) = 0
    have ha₀ : L a = 0 := LinearMap.mem_ker.mp ha
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      have hreal : L (dM ((1 : ℂ) ⊗ₜ[ℝ] X) a) = 0 := by
        funext m
        rw [hDeriv', ha₀]
        simp
      rw [show c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      rw [map_smul, LinearMap.smul_apply, map_smul, hreal, smul_zero]
    | add Z W hZ hW =>
      rw [map_add, LinearMap.add_apply, map_add, hZ, hW, add_zero]
  let Q := Langlands.Algebra.UniversalEnveloping.quotientLieAction dM L.ker hstable
  let e := L.quotKerEquivRange
  let dW : P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ L.range :=
    (e.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp Q
  have hL (Z : P.zeroLevi.complexLieAlgebra) (a : V) :
      L.rangeRestrict (dM Z a) = dW Z (L.rangeRestrict a) := by
    change e (L.ker.mkQ (dM Z a)) = e (Q Z (e.symm (e (L.ker.mkQ a))))
    rw [e.symm_apply_apply]
    rfl
  obtain ⟨p, hpfin, hp⟩ := P.realParabolicCenterProjectionFinite
  have hcenter := P.parabolicCenterTransfer hz ν p hp dV dW L.rangeRestrict
    (fun X hX a => Subtype.ext (hN X hX a))
    (fun X a => hL ((1 : ℂ) ⊗ₜ[ℝ] X) a)
    (fun X a => Subtype.ext (hSplit X a))
    χ hχ
  refine ⟨L.range, dW, L.rangeRestrict y, rfl, ?_, ?_,
    P.zeroLeviCenterFiniteness hz ν p hpfin dW (L.rangeRestrict y) χ (fun z => hcenter z y)⟩
  · intro f
    obtain ⟨a, ha⟩ := f.property
    rw [← ha]
    exact hSmooth a
  · intro X f m
    obtain ⟨a, ha⟩ := f.property
    have hf : L.rangeRestrict a = f := Subtype.ext ha
    rw [← hf, ← hL]
    exact hDeriv' X a m

end Langlands.RealReductive.ParabolicPair
