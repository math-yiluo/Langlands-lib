import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral
import Langlands.Analysis.ManifoldTestDistribution

/-! # Smooth normalized constant terms on twisted spaces -/

noncomputable section
namespace Langlands.Endoscopy.Transfer.Archimedean

open Langlands.Analysis SimultaneousTransfer
open MeasureTheory QuotientIntegration HarmonicAnalysis
open scoped NNReal ENNReal Manifold ContDiff
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type u} [TopologicalSpace X]
  {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {Y : Type u} [TopologicalSpace Y]

/-- Iwasawa coordinates for a twisted Levi. The positive square root of the
modulus need not be locally constant. -/
structure ParabolicChart (B : TwistedSpace G X) (C : TwistedSpace M Y) where
  ambient : B.IsTopological
  levi : C.IsTopological
  i : M →ₜ* G
  inj : Function.Injective i
  j : Y → X
  left : ∀ m y, j (C.left m y) = B.left (i m) (j y)
  right : ∀ y m, j (C.right y m) = B.right (j y) (i m)
  U : Subgroup G
  closed : IsClosed (U : Set G)
  product : Topology.IsClosedEmbedding (fun q : Y × U => B.right (j q.1) q.2.val)
  K : Subgroup G
  compact : IsCompact (K : Set G)
  du : Measure U
  dk : Measure K
  [haarU : du.IsHaarMeasure]
  [haarK : dk.IsHaarMeasure]
  adU : Y → (U ≃ₜ* U)
  restrict : ∀ y u, (adU y u).val = B.ad (j y) u.val
  root : Y → ℝ≥0
  positive : ∀ y, 0 < root y
  modulus : ∀ y, du.map (adU y) = ((root y : ℝ≥0∞) ^ 2)⁻¹ • du

attribute [instance] ParabolicChart.haarU ParabolicChart.haarK

namespace ParabolicChart
variable {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C)

/-- Coordinate map for the product of the two right factors in the Iwasawa formula. -/
def uk (z : P.U × P.K) : G := z.1.val * z.2.val

/-- The measure convention fixes the product measure on U × K. -/
def Iwasawa [MeasurableSpace M] (dg : Measure G) (dm : Measure M) : Prop :=
  dg = (dm.prod (P.du.prod P.dk)).map (fun q : M × (P.U × P.K) => P.i q.1 * P.uk q.2)

/-- Average by the twisting character and integrate over the radical. -/
def constant (χ : G →* ℂˣ) (f : X → ℂ) (y : Y) : ℂ :=
  (P.root y : ℂ) * ∫ z : P.U × P.K,
    (χ z.2.val : ℂ) * f (B.conj z.2.val (B.right (P.j y) z.1.val)) ∂P.du.prod P.dk

/-- The right unipotent coordinate in `u⁻¹ j(y) u`. -/
def commutator (y : Y) (u : P.U) : P.U := (P.adU y).symm u⁻¹ * u

/-- Change of variables on the unipotent radical along one Levi orbit.
The scalar is the absolute Jacobian of the commutator map. -/
def Jacobian (p : Y) (a : ℝ≥0) : Prop :=
  0 < a ∧ ∀ m : M, P.du.map (P.commutator (C.conj m p)) = (a : ℝ≥0∞)⁻¹ • P.du ∧
    P.root (C.conj m p) = P.root p

end ParabolicChart

/-- The normalized parabolic integral defines a linear map on smooth tests.
Only the parameter and ambient coordinate maps require smoothness. -/
def ParabolicTestStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type u} [TopologicalSpace X] [T2Space X]
    {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    (B : TwistedSpace G X) (C : TwistedSpace M Y) (P : ParabolicChart B C)
    (V W T : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [ChartedSpace V X] [ChartedSpace W Y] [IsManifold 𝓘(ℝ, W) ∞ Y]
    [ChartedSpace T G] [IsManifold 𝓘(ℝ, T) ∞ G],
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun y => (P.root y : ℂ)) →
    ContMDiff (𝓘(ℝ, W).prod (𝓘(ℝ, T).prod 𝓘(ℝ, T))) 𝓘(ℝ, V) ∞
      (fun q : Y × G × G => B.conj q.2.2 (B.right (P.j q.1) q.2.1)) →
    ∀ χ : G →* ℂˣ, Continuous (fun g => (χ g : ℂ)) →
    ∃ L : ManifoldTestFunction 𝓘(ℝ, V) X →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, W) Y,
      ∀ f, (L f).val = P.constant χ f.val

/-- Descent of the twisted orbital integral under compatible Iwasawa,
centralizer and commutator measures. -/
def ParabolicOrbitStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type u} [TopologicalSpace X] [T2Space X]
    {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    (B : TwistedSpace G X) (C : TwistedSpace M Y) (P : ParabolicChart B C)
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure],
    P.Iwasawa dg dm → ∀ (p : Y) (A : Subgroup M) (H : Subgroup G)
    (l : OrbitMeasure dm A) (r : OrbitMeasure dg H)
    (e : A ≃ₜ* H), (∀ a : A, (e a).val = P.i a.val) → MeasurePreserving e l.dh r.dh →
    ∀ (hl : A ≤ C.centralizer p) (hr : H ≤ B.centralizer (P.j p))
      (a : ℝ≥0) (dG dM : ℂ), P.Jacobian p a → dG = dM * (P.root p : ℂ) * (a : ℂ) →
    ∀ (χ : G →* ℂˣ), Continuous (fun g => (χ g : ℂ)) → P.U ≤ χ.ker →
    ∀ f : X → ℂ, Continuous f → Integrable (weightedOrbit B (P.j p) hr χ f) r.ν →
      dM * orbital C p hl l (χ.comp P.i.toMonoidHom) (P.constant χ f) =
      dG * orbital B (P.j p) hr r χ f

/-- Smooth constant terms and the normalized comparison on each common orbit. -/
def ParabolicStatement : Prop :=
  ParabolicTestStatement.{u} ∧ ParabolicOrbitStatement.{u}

end Langlands.Endoscopy.Transfer.Archimedean
