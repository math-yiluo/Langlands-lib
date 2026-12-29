import Langlands.Stabilization.Local.TwistedBlockSpectrum
import Langlands.Stabilization.Local.Schwartz.RationalityProof
import Langlands.Stabilization.Local.Schwartz.CuspidalVanishingProof

/-! # Laurent continuation after finite compression -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open HarmonicAnalysis Spectral Weighted WeightedPadic Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z
variable {V : Type z} [AddCommGroup V] [Module ℝ V]
  {Λ : AddSubgroup V} {κ : Type z} {r : κ → V}

namespace TraceBlocks

private theorem polynomial_mem (c : Λ →₀ ℂ) : laurent c ∈ regular Λ := by
  have h : laurent c = ∑ x ∈ c.support, monomial x * (fun _ : Torus Λ => c x) := by
    funext t
    simp only [laurent, Finsupp.sum, Finset.sum_apply, Pi.mul_apply]
  rw [h]
  exact (regular Λ).sum_mem fun x _ =>
    (regular Λ).mul_mem (monomial_mem_regular x) (const_mem_regular (c x))

private theorem on_contour (c : Λ →₀ ℂ) (t : RealTorus Λ) :
    laurent c (contour 0 t) = c.sum fun x a => phase x t * a := by
  simp [laurent, Finsupp.sum, Schwartz.monomial_contour]

private theorem quotient (c n : Λ →₀ ℂ) (hc : ClearsByCoroots r c) :
    IsCorootRational r (fun t => (laurent c t)⁻¹ * laurent n t) := by
  obtain ⟨L, hl, q, hq, eq⟩ := hc
  refine ⟨L, hl, laurent n * q, (regular Λ).mul_mem (polynomial_mem n) hq, ?_⟩
  intro t ht
  rw [eq, Pi.mul_apply] at ht
  rw [eq, Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_left_comm (laurent n t),
    ← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul ht), one_mul]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}

private theorem continuation
    (poly : IntegratedPolynomialStatement.{0,z,0,0,0,0})
    (wt : WeightedCharacterStatement.{0,z,0,0,0,0,0})
    (full : FullLattice Λ) (f : SchwartzBruhat (rationalPoints X.G))
    (J : RealTorus Λ → Distribution (rationalPoints X.G))
    (hj : J ∈ Submodule.span ℂ (blockCharacters X Λ r)) :
    ∃ Z : Torus Λ → ℂ, IsCorootRational r Z ∧ TorusSmooth (imaginaryRestriction Z) ∧
      ∀ t, imaginaryRestriction Z t = J t f := by
  induction hj using Submodule.span_induction with
  | mem j hj =>
    obtain ⟨T, hj⟩ := hj
    obtain ⟨factors, formula⟩ :=
      (poly T.action X.D.dg full T.polynomial).2 T.block T.covers
    obtain ⟨W, hw, _⟩ := (wt T.Φ T.a T.block T.action X.D.dg T.locus full
      T.roots T.levi T.dense T.good T.compatible factors).2.2.1
    obtain ⟨⟨i, n, he⟩, smooth, _⟩ := formula W hw (fun i => (T.good i).1) f
    let Z := fun t => (laurent (T.block i).denominator t)⁻¹ * laurent n t
    have eq : imaginaryRestriction Z = fun t => T.action.weightedCharacter X.D.dg W t f := by
      funext t
      refine Eq.trans ?_ (he t).symm
      simp only [imaginaryRestriction, Z, on_contour, WeightBlock.den]
    refine ⟨Z, quotient _ _ (T.poles i), ?_, ?_⟩
    · rw [eq]
      exact smooth
    · rw [hj W hw, eq]
      exact fun _ => rfl
  | zero =>
    exact ⟨0, isCorootRational_zero, fun _ _ => contDiff_const, fun _ => rfl⟩
  | add j k _ _ hj hk =>
    obtain ⟨Z, hz, sz, ez⟩ := hj
    obtain ⟨Y, hy, sy, ey⟩ := hk
    refine ⟨Z + Y, isCorootRational_add hz hy, fun n e => (sz n e).add (sy n e), ?_⟩
    intro t
    exact congrArg₂ (· + ·) (ez t) (ey t)
  | smul c j _ hj =>
    obtain ⟨Z, hz, sz, ez⟩ := hj
    have hc := isCorootRational_add_smul isCorootRational_zero hz c
    rw [zero_add] at hc
    refine ⟨c • Z, hc, fun n e => contDiff_const.smul (sz n e), ?_⟩
    intro t
    exact congrArg (c • ·) (ez t)

end TraceBlocks

theorem twistedBlockSpectrum : TwistedBlockSpectrumStatement.{w,z} := by
  intro poly wt F _ _ _ _ M N _ _ G L D S H A l V _ _ Λ full e κ r h g hg i f B d hd
  exact TraceBlocks.continuation (X := G g) poly wt full f _ (h g hg i d hd)

end Langlands.Stabilization.Local.Twisted
