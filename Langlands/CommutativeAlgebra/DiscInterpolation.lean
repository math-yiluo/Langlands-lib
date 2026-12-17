import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Interpolation of sections of smooth affine schemes on a formal disc -/

universe u v w

namespace Langlands.CommutativeAlgebra

/-- Completeness for an ideal allows smooth lifting from any smaller finitely
generated ideal. -/
def SmallerIdealLiftingStatement : Prop :=
  ∀ {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    [Algebra.FormallySmooth R S] {A : Type w} [CommRing A] [Algebra R A]
    {I J : Ideal A} [IsAdicComplete J A], I.FG → I ≤ J →
    ∀ f : S →ₐ[R] A ⧸ I, ∃ g : S →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp g = f

/-- A family on the closed fibre lifts with prescribed values at two separated
points of the parameter scheme, provided those values lift the given family. -/
def DiscInterpolationStatement : Prop :=
  SmallerIdealLiftingStatement.{u,v,w} ∧
  ∀ {K : Type u} [Field K] {S : Type v} [CommRing S] [Algebra (PowerSeries K) S]
    [Algebra.FormallySmooth (PowerSeries K) S] {B : Type w} [CommRing B] [Algebra K B]
    [IsNoetherianRing B] (p q : B →ₐ[K] K) (b : B), p b = 0 → q b = 1 →
    ∀ (x y : S →ₐ[PowerSeries K] PowerSeries K) (z : S →+* B),
    (∀ r, z (algebraMap (PowerSeries K) S r) = algebraMap K B (PowerSeries.constantCoeff r)) →
    (∀ s, p (z s) = PowerSeries.constantCoeff (x s)) →
    (∀ s, q (z s) = PowerSeries.constantCoeff (y s)) →
    ∃ f : S →ₐ[PowerSeries K] PowerSeries B,
      (∀ s, PowerSeries.constantCoeff (f s) = z s) ∧
      (∀ s, PowerSeries.map p.toRingHom (f s) = x s) ∧
      (∀ s, PowerSeries.map q.toRingHom (f s) = y s)

end Langlands.CommutativeAlgebra
