import Langlands.Stabilization.Local.WeightedPadic.RationalWeightedCharacter
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! Ordinary normalization of the rational p-adic induced picture and its height coefficients. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory MeasureTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Spectral
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.WeightedPadic
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe p v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {L : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
    (C : RationalChambers L e R a) (τ : TemperedOmega.{p} M)

/-- The common choice of origins for ordinary parabolic induction. -/
structure PadicOrigin (L : SourceLevi X M) (τ : TemperedOmega.{p} M) : Prop where
  ambient : X.α = Iso.refl _
  levi : M.α = Iso.refl _
  base : L.L.z = 1
  trivial : X.D.ω = 1
  action : τ.A = 1

namespace PadicOrigin

variable {τ} (O : PadicOrigin L τ)

include O in
theorem right (x : rationalPoints X.G) : (rationalTwist X.α).right 1 x = x := by
  change 1 * rationalPoints.mapEquiv X.α x = x
  rw [one_mul, O.ambient]
  change x ≫ (Iso.refl X.G).hom.hom.hom = x
  simp only [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]

include O in
theorem base_one : C.baseChart.L.chart.j 1 = 1 := by
  change (C.A.parabolic C.A.base).chart.j 1 = 1
  rw [C.origins, L.L.origin, O.base, map_one, one_mul]

include O in
/-- The Haar modulus of conjugation by the identity is one. -/
theorem root_one : C.baseChart.L.chart.root 1 = 1 := by
  let P := C.baseChart.L.chart
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  have ht : (P.adU 1 : P.U → P.U) = id := by
    funext u
    apply Subtype.ext
    rw [P.restrict, show P.j 1 = 1 from O.base_one C]
    have he := (rationalTwist X.α).right_eq_left_ad 1 u.val
    rw [O.right] at he
    change u.val = (rationalTwist X.α).ad 1 u.val * 1 at he
    rw [mul_one] at he
    exact he.symm
  have hm := P.modulus 1
  rw [ht, Measure.map_id] at hm
  apply (sq_eq_sq₀ zero_le zero_le).mp
  apply ParabolicChart.scale_unique P.du
  simpa only [ENNReal.coe_pow, one_pow, ENNReal.coe_one, inv_one, one_smul] using hm.symm

include O in
theorem origin_one (T : ∀ s, C.Space τ ≃ₗ[ℂ] sections C.baseChart e τ s)
    (P : InducedAction Λ (rationalPoints X.G) (C.Space τ)) (h : Induces C.baseChart e τ T P)
    (s : RealTorus Λ) : P.origin s = 1 := by
  refine LinearMap.ext fun f => (T s).injective (Subtype.ext (funext fun x => ?_))
  have he := h.2 s 1 f x 1 x (by rw [O.base_one C, mul_one, O.right])
  have h0 : (twistedHeight M.α).height 1 = 0 := by
    change 0 + (twistedLog M.α).rangeRestrict 0 = 0
    rw [map_zero, add_zero]
  simp only [map_one, Module.End.one_apply, O.trivial, MonoidHom.one_apply, Units.val_one,
    O.root_one C, h0, map_zero, phase, AddSubgroup.coe_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, O.action, mul_one,
    NNReal.coe_one, Complex.ofReal_one, one_smul] at he
  exact he

include O in
theorem trace_eq (T : ∀ s, C.Space τ ≃ₗ[ℂ] sections C.baseChart e τ s)
    (P : InducedAction Λ (rationalPoints X.G) (C.Space τ)) (h : Induces C.baseChart e τ T P)
    (W : RealTorus Λ → Module.End ℂ (C.Space τ)) (s : RealTorus Λ)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    P.weightedCharacter X.D.dg W s f =
      let U := Langlands.Character.finiteRankIntegratedAction X.D.dg (P.ρ s) (P.admissible s) f
      FiniteRankEnd.trace ⟨(W s).comp U.val, U.property.comp_left _⟩ := by
  rw [InducedAction.weightedCharacter, O.origin_one C T P h s, BaseChange.twistedDistribution_apply]
  exact (FiniteRankEnd.trace_comp_of_hasNoetherianRange _
    (Langlands.Character.finiteRankIntegratedAction X.D.dg (P.ρ s) (P.admissible s) f).property
    (W s)).symm

end PadicOrigin

/-- Ordinary weighted Fourier coefficient on the given space of induced sections. -/
def ordinaryCoefficient (P : InducedAction Λ (rationalPoints X.G) (C.Space τ))
    (W : RealTorus Λ → Module.End ℂ (C.Space τ)) (σ : Measure (RealTorus Λ))
    (y : HeightImage M.α) (f : SchwartzBruhat (rationalPoints X.G)) : ℂ :=
  ∫ s, phase (-(e y)) s *
    (let U := Langlands.Character.finiteRankIntegratedAction X.D.dg (P.ρ s) (P.admissible s) f
     FiniteRankEnd.trace ⟨(W s).comp U.val, U.property.comp_left _⟩) ∂σ

/-- One compact picture and one weight work for every height, Haar normalization and test. -/
theorem PadicOrigin.ordinary_family {τ : TemperedOmega.{p} M} (O : PadicOrigin L τ)
    {J : RationalFamily.{p} X M Λ} (h : C.IsWeightedFamily J) :
    ∃ T P W, SameRestriction C.baseChart e τ T ∧ Induces C.baseChart e τ T P ∧
      C.IsWeight τ W ∧ ∀ σ y f, rationalCoefficient e σ J τ y f =
        ordinaryCoefficient C τ P W σ y f := by
  obtain ⟨T,P,W,hT,hP,hW,hJ⟩ := h τ
  refine ⟨T,P,W,hT,hP,hW,fun σ y f => ?_⟩
  unfold rationalCoefficient heightCoefficient ordinaryCoefficient
  rw [hJ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s =>
    congrArg (phase (-(e y)) s * ·) (O.trace_eq C T P hP W s f))

end Langlands.Stabilization.Ordinary.Spectral
