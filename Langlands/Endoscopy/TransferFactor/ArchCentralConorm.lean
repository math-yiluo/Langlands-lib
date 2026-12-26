import Langlands.Endoscopy.TransferFactor.ArchCentralFamily
import Langlands.Stabilization.TwistedElliptic.OrbitalAverage

/-! # Split central translation of an unaveraged comparison at rational conorms -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals Stabilization.TwistedElliptic
open Global Centralizer GaloisH1 StableIndexCount OrbitalAverage
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w

attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}
  {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]

set_option maxHeartbeats 500000 in
theorem orbital_smul {q : A.M.FPoints D} (r : A.OrbitalData D q)
    (c : ℂ) (g : A.FunctionSpace D) : r.orbital (c • g) = c * r.orbital g := by
  unfold EllipticEndoscopy.OrbitalData.orbital Kappa.orbital
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [Kappa.integrand, EllipticEndoscopy.pull, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul]
  exact mul_left_comm _ _ _

/-- Evaluation coordinates for a product of local tests, with fixed factors away from
these places. On the target the translation uses the split conorm in `m`. -/
structure Coordinates (P : ∀ i, Local (positiveTwistedCentre θ) (K i)) (m : A.Measures D ha) where
  src : ∀ i, AdelicGroupPoints F G → rationalPoints (P i).C.G
  tgt : ∀ i, A.APoints D → rationalPoints (P i).C.J
  src_mul : ∀ i (x : positiveTwistedCentre θ) y, src i (x.val * y) = ((P i).z x).val * src i y
  tgt_mul : ∀ i (x : positiveTwistedCentre θ) y,
    tgt i (A.chart D y (m.n x).val) = ((P i).w x).val * tgt i y
  srcTail : Test G
  tgtTail : A.FunctionSpace D
  src_fixed : ∀ (x : positiveTwistedCentre θ) y, srcTail (x.val * y) = srcTail y
  tgt_fixed : ∀ (x : positiveTwistedCentre θ) y, tgtTail (A.chart D y (m.n x).val) = tgtTail y

namespace Coordinates

variable {P : ∀ i, Local (positiveTwistedCentre θ) (K i)} {m : A.Measures D ha}
  (e : Coordinates P m)

def source (f : ∀ i, ManifoldTestFunction 𝓘(ℝ, (P i).C.V) (rationalPoints (P i).C.G)) :
    Test G := fun y => e.srcTail y * ∏ i, (f i).val (e.src i y)

def target (g : ∀ i, auxiliaryTests (P i).C.S (P i).C.W) :
    A.FunctionSpace D := fun y => e.tgtTail y * ∏ i, (g i).val (e.tgt i y)

abbrev f₀ := e.source (fun i => (P i).C.f)
abbrev g₀ := e.target (fun i => (P i).C.g)

/-- Unaveraged comparison for arbitrary matching local tests with the fixed remaining
factors. This includes every linked rational conorm, with no strong regularity condition. -/
def PureMatching : Prop :=
  ∀ (f : ∀ i, ManifoldTestFunction 𝓘(ℝ, (P i).C.V) (rationalPoints (P i).C.G))
    (g : ∀ i, auxiliaryTests (P i).C.S (P i).C.W),
    (∀ i, Matches (P i).C.N (P i).C.D (P i).C.S (P i).C.b (f i) (g i)) →
    MatchesAtConorms A D (e.source f) (e.target g)

theorem source_pull (x : positiveTwistedCentre θ) :
    e.source (fun i => Central.pull (P i).C.V ((P i).z x) (P i).C.f) = translate x e.f₀ := by
  funext y
  simp only [OrbitalAverage.translate, f₀, source, e.src_fixed, e.src_mul]
  rfl

theorem target_pull (x : positiveTwistedCentre θ) :
    e.target (fun i => (((P i).a x)⁻¹ : ℂˣ).val •
      translatedAux (P i).C.S (P i).C.W ((P i).w x) (P i).C.g) =
      ((multiplier (fun i => (P i).a) x)⁻¹ : ℂˣ).val • shift A D (m.n x) e.g₀ := by
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, OrbitalAverage.shift, g₀, target, e.tgt_fixed, e.tgt_mul]
  change e.tgtTail y * (∏ i, (((P i).a x)⁻¹ : ℂˣ).val *
    (P i).C.g.val (((P i).w x).val * e.tgt i y)) = _
  rw [Finset.prod_mul_distrib, mul_left_comm, ← Units.coe_prod, Finset.prod_inv_distrib]
  rfl

/-- The inverse multiplier belongs on the target test in the comparison. -/
theorem normalized (h : e.PureMatching) (x : positiveTwistedCentre θ) :
    MatchesAtConorms A D (translate x e.f₀)
      (((multiplier (fun i => (P i).a) x)⁻¹ : ℂˣ).val • shift A D (m.n x) e.g₀) := by
  rw [← e.source_pull, ← e.target_pull]
  apply h
  intro i
  let B := P i
  exact ((centralTranslation.{v,u} B.C.G B.C.H B.C.J B.C.V B.C.W B.C.α B.C.β B.C.φ
    B.C.N B.C.D B.C.E B.C.S B.C.b B.C.f).1 B.C.g B.C.matchesAtOne _ _ _
    (B.sourceAligned x) (B.targetAligned x) (B.compatible x)).2

/-- The same fixed tests acquire the product of the local multipliers. -/
theorem weighted (h : e.PureMatching) (x : positiveTwistedCentre θ)
    (U : AdmissibleTriple D) (q : A.M.FPoints D) (link : U.A.Links A D U.point q)
    (r : A.OrbitalData D q) :
    r.orbital (shift A D (m.n x) e.g₀) =
      (multiplier (fun i => (P i).a) x : ℂ) * U.pair.orbital (translate x e.f₀) := by
  rw [← e.normalized h x U q link r, orbital_smul, ← mul_assoc, Units.mul_inv, one_mul]

theorem matchesTranslates (h : e.PureMatching) (hc : multiplier (fun i => (P i).a) = 1) :
    MatchesTranslates m e.f₀ e.g₀ := by
  intro x
  simpa only [hc, MonoidHom.one_apply, inv_one, Units.val_one, one_smul] using e.normalized h x

theorem averagedMatching (h : e.PureMatching) (hc : multiplier (fun i => (P i).a) = 1)
    (H : Inputs.{u}) {hG : IsConnectedReductive G} (hθ : IsQuasiSemisimple θ 1)
    (hr : SplitRegular θ) (M : EllipticMeasures hG θ)
    (hf : IsTest hG e.f₀) (hg : A.TestFunction D e.g₀) :
    m.AveragedMatching M e.g₀ e.f₀ :=
  averaged H hθ hr M m hf hg (e.matchesTranslates h hc)

end Coordinates
end Langlands.Endoscopy.TransferFactor.ArchCentral
