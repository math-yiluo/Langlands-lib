import Langlands.Endoscopy.Weighted.OrbitConcentration
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

/-! # The normalized induction integral on a point orbit -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis
open scoped NNReal
namespace Langlands.Endoscopy.Weighted.OrbitalGerm.OrbitMeasure

universe u v s t
variable {A B : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {Y : Type t} [TopologicalSpace Y]
  {p : A.Index → C} {q : B.Index → Y} {O : OrbitalSpace A p} {Q : OrbitalSpace B q}
  {x : O.X} (L : OrbitMeasure O x)

def atPoint (a : LeftQuotient L.Z) : O.X := (L.e a.out)⁻¹ • x

def multiplier (a : LeftQuotient L.Z) : ℂ := (O.ω (L.e a.out) : ℂ)

theorem atPoint_mk (m : L.M) : L.atPoint (leftQuotientMap L.Z m) = (L.e m)⁻¹ • x := by
  have hz : m * (leftQuotientMap L.Z m).out⁻¹ ∈ L.Z :=
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out m)
  have h := L.fixes ⟨_, hz⟩
  change L.e (m * (leftQuotientMap L.Z m).out⁻¹) • x = x at h
  rw [map_mul, map_inv, mul_smul] at h
  exact eq_inv_smul_iff.mpr h

theorem continuous_atPoint : Continuous L.atPoint := by
  apply (leftQuotient_isOpenQuotientMap L.Z).isQuotientMap.continuous_iff.mpr
  rw [show L.atPoint ∘ leftQuotientMap L.Z = fun m => (L.e m)⁻¹ • x from funext L.atPoint_mk]
  exact L.cont.inv.smul continuous_const

theorem continuous_multiplier (rel : ∀ g : O.G, g • x = x → O.ω g = 1) :
    Continuous L.multiplier := by
  have eq (m : L.M) : L.multiplier (leftQuotientMap L.Z m) = (O.ω (L.e m) : ℂ) := by
    have hz : m * (leftQuotientMap L.Z m).out⁻¹ ∈ L.Z :=
      QuotientGroup.rightRel_apply.mp (Quotient.mk_out m)
    have h := rel _ (L.fixes ⟨_, hz⟩)
    change O.ω (L.e (m * (leftQuotientMap L.Z m).out⁻¹)) = 1 at h
    rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at h
    exact congrArg Units.val h.symm
  apply (leftQuotient_isOpenQuotientMap L.Z).isQuotientMap.continuous_iff.mpr
  rw [show L.multiplier ∘ leftQuotientMap L.Z = fun m => (O.ω (L.e m) : ℂ) from funext eq]
  exact ((O.smooth.comp_continuous L.cont).comp Units.val).continuous

variable {G M : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [Group M] [TopologicalSpace M] {T : TwistedSpace G Q.X} {S : TwistedSpace M O.X}
  (P : ParabolicChart T S) (ω : G →* ℂˣ)

/-- Conjugate the source point, insert the radical variable, then
conjugate by the compact coordinate. -/
def inducedPoint (a : LeftQuotient L.Z × (P.U × P.K)) : Q.X :=
  T.conj a.2.2.val (T.right (P.j (L.atPoint a.1)) a.2.1.val)

def inducedWeight (a : LeftQuotient L.Z × (P.U × P.K)) : ℂ :=
  (ω a.2.2.val : ℂ) * ((P.root (L.atPoint a.1) : ℂ) * L.multiplier a.1)

variable [IsTopologicalGroup G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

omit [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
theorem continuous_inducedPoint : Continuous (L.inducedPoint P) :=
  P.continuous_conjRight.comp ((L.continuous_atPoint.comp continuous_fst).prodMk continuous_snd)

omit [BorelSpace G] [T2Space G] [SecondCountableTopology G] [IsTopologicalGroup G] in
theorem continuous_inducedWeight (rel : ∀ g : O.G, g • x = x → O.ω g = 1)
    (hω : Continuous fun g => (ω g : ℂ)) : Continuous (L.inducedWeight P ω) := by
  have hc : Continuous fun a => (P.root (L.atPoint a) : ℂ) :=
    ((P.smooth.comp_continuous L.continuous_atPoint).comp (fun a : ℝ≥0 => (a : ℂ))).continuous
  exact (hω.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
    ((hc.mul (L.continuous_multiplier rel)).comp continuous_fst)

theorem inner_integral (hω : Continuous fun g => (ω g : ℂ)) (f : SchwartzBruhat Q.X)
    (a : LeftQuotient L.Z) :
    (∫ z, f (L.inducedPoint P (a, z)) * L.inducedWeight P ω (a, z) ∂P.du.prod P.dk) =
      L.integrand (P.constantTest ω hω f) a := by
  rw [integrand, P.constantTest_apply, ParabolicChart.constant, ← integral_const_mul,
    ← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [inducedPoint, inducedWeight, atPoint, multiplier]
  ring

private def magnitude (f : SchwartzBruhat Q.X) : SchwartzBruhat Q.X :=
  ⟨fun a => (‖f a‖ : ℂ), f.locallyConstant.comp (fun z : ℂ => (‖z‖ : ℂ)),
    f.hasCompactSupport.norm.comp_left Complex.ofReal_zero⟩

theorem inner_norm (unit : ∀ k : P.K, ‖(ω k.val : ℂ)‖ = 1) (f : SchwartzBruhat Q.X)
    (a : LeftQuotient L.Z) :
    (∫ z, ‖f (L.inducedPoint P (a, z)) * L.inducedWeight P ω (a, z)‖ ∂P.du.prod P.dk) =
      ‖L.integrand (P.constantTest 1 continuous_const (magnitude f)) a‖ := by
  let b (z : P.U × P.K) := ‖f (L.inducedPoint P (a, z))‖
  have eq : (∫ z, (b z : ℂ) ∂P.du.prod P.dk) = ((∫ z, b z ∂P.du.prod P.dk : ℝ) : ℂ) :=
    integral_complex_ofReal
  have he : P.constantTest 1 continuous_const (magnitude f) (L.atPoint a) =
      (P.root (L.atPoint a) : ℂ) * ∫ z, (b z : ℂ) ∂P.du.prod P.dk := by
    simp only [P.constantTest_apply, ParabolicChart.constant, MonoidHom.one_apply,
      Units.val_one, one_mul]
    rfl
  change _ = ‖P.constantTest 1 continuous_const (magnitude f) (L.atPoint a) * L.multiplier a‖
  rw [he, eq, norm_mul, norm_mul, Complex.norm_real (∫ z, b z ∂P.du.prod P.dk), Real.norm_of_nonneg
    (integral_nonneg (show ∀ z, 0 ≤ b z from fun _ => norm_nonneg _))]
  simp only [inducedWeight, norm_mul, unit, one_mul, integral_mul_const]
  unfold b
  ring

variable [SFinite P.du] [SFinite P.dk]
  (rel : ∀ g : O.G, g • x = x → O.ω g = 1) (desc : L.Descends)
  (hω : Continuous fun g => (ω g : ℂ)) (unit : ∀ k : P.K, ‖(ω k.val : ℂ)‖ = 1)

include rel desc hω unit in
theorem integrable_induced (f : SchwartzBruhat Q.X) :
    Integrable (fun z => f (L.inducedPoint P z) * L.inducedWeight P ω z)
      (L.ν.prod (P.du.prod P.dk)) := by
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hc : Continuous (fun z => f (L.inducedPoint P z) * L.inducedWeight P ω z) :=
    (f.continuous.comp (L.continuous_inducedPoint P)).mul
    (L.continuous_inducedWeight P ω rel hω)
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · refine ae_of_all _ fun a => ?_
    have hi := (P.integrable_constant ω hω f (L.atPoint a)).mul_const
      ((P.root (L.atPoint a) : ℂ) * L.multiplier a)
    apply hi.congr
    refine ae_of_all _ fun z => ?_
    simp only [inducedPoint, inducedWeight]
    ring
  · simp only [L.inner_norm P ω unit f]
    exact (desc _).1.norm

include rel desc unit in
theorem concentrated [SFinite L.ν] [TopologicalSpace A.Index] (N : Unramified.ConstantTermRows p q)
    (hω : Continuous fun g => (ω g : ℂ))
    (ht : ∀ f, O.test (P.constantTest ω hω f) = N.onTests (Q.test f))
    {γ : Dist A} (rep : L.Represents γ) {V : Set Q.X}
    (hv : ∀ᵐ z ∂L.ν.prod (P.du.prod P.dk), L.inducedPoint P z ∈ V) :
    Q.Concentrated.{u,v,t,u} (N.induce γ) V := by
  refine ⟨_, _, L.ν.prod (P.du.prod P.dk), L.inducedPoint P,
    fun z => L.inducedWeight P ω z * L.scale, hv, fun f => ?_⟩
  have hi := L.integrable_induced P ω rel desc hω unit f
  simp only [← mul_assoc]
  refine ⟨hi.mul_const _, ?_⟩
  change γ (N.onTests (Q.test f)) = _
  rw [← ht, rep, value, integral_mul_const, integral_prod _ hi, mul_comm L.scale]
  exact congrArg (· * L.scale) (integral_congr_ae (ae_of_all _ fun a =>
    (L.inner_integral P ω hω f a).symm))

end Langlands.Endoscopy.Weighted.OrbitalGerm.OrbitMeasure
