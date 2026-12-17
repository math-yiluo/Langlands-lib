import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction
import Langlands.Analysis.Local.QuotientProductPushforward

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory QuotientIntegration HarmonicAnalysis
open scoped NNReal ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {Y : Type z} [TopologicalSpace Y]

/-- Coordinates for normalized parabolic descent on twisted spaces. -/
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
  smooth : IsLocallyConstant root
  modulus : ∀ y, du.map (adU y) = ((root y : ℝ≥0∞) ^ 2)⁻¹ • du

attribute [instance] ParabolicChart.haarU ParabolicChart.haarK

namespace ParabolicChart
variable {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C)

/-- Coordinate map for the product of the two right factors in the Iwasawa formula. -/
def uk (z : P.U × P.K) : G := z.1.val * z.2.val

/-- The measure convention fixes the product measure on U × K. -/
def Iwasawa [MeasurableSpace M] (dg : Measure G) (dm : Measure M) : Prop :=
  dg = (dm.prod (P.du.prod P.dk)).map (fun q : M × (P.U × P.K) => P.i q.1 * P.uk q.2)

/-- The normalized test integral with the character for right conjugation. -/
def constant (ω : G →* ℂˣ) (f : SchwartzBruhat X) (y : Y) : ℂ :=
  (P.root y : ℂ) * ∫ z : P.U × P.K,
    (ω z.2.val : ℂ) * f (B.conj z.2.val (B.right (P.j y) z.1.val)) ∂P.du.prod P.dk

/-- The right unipotent coordinate in `u⁻¹ j(y) u`. -/
def commutator (y : Y) (u : P.U) : P.U := (P.adU y).symm u⁻¹ * u

/-- Change of variables on the unipotent radical along one Levi orbit.
The scalar is the absolute Jacobian of the commutator map. -/
def Jacobian (p : Y) (a : ℝ≥0) : Prop :=
  0 < a ∧ ∀ m : M, P.du.map (P.commutator (C.conj m p)) = (a : ℝ≥0∞)⁻¹ • P.du ∧
    P.root (C.conj m p) = P.root p

variable [MeasurableSpace M] [BorelSpace M] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

/-- Iwasawa integration on the neutral centralizer quotients. -/
theorem quotientMeasure (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (h : P.Iwasawa dg dm) (A : Subgroup M) (H : Subgroup G)
    (l : OrbitMeasure dm A) (r : OrbitMeasure dg H)
    (e : A ≃ₜ* H) (he : ∀ a : A, (e a).val = P.i a.val) (hp : MeasurePreserving e l.dh r.dh) :
    r.ν = (l.ν.prod (P.du.prod P.dk)).map
      (quotientProductMap A H P.i P.uk (fun a => he a ▸ (e a).property)) := by
  have hc : Continuous P.uk := by unfold uk; fun_prop
  have hs : dg = (1 : ℝ≥0) • (dm.prod (P.du.prod P.dk)).map
      (fun q : M × (P.U × P.K) => P.i q.1 * P.uk q.2) := by rw [one_smul]; exact h
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  simpa only [one_smul] using quotientMeasure_eq_smul_map_product A H P.i P.uk
    l.closed r.closed hc e he dm dg l.dh r.dh hp.map_eq (P.du.prod P.dk) l.ν r.ν
    l.compat r.compat 1 hs

end ParabolicChart

/-- The normalized constant term defines a linear map on Schwartz–Bruhat tests. -/
def ParabolicTestStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    (B : TwistedSpace G X) (C : TwistedSpace M Y) (P : ParabolicChart B C)
    (ω : G →* ℂˣ), Continuous (fun g => (ω g : ℂ)) →
    ∃! T : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y, ∀ f y, T f y = P.constant ω f y

/-- Equality of the two normalized orbital integrals for a common neutral
centralizer and compatible discriminants. -/
def ParabolicOrbitStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    (B : TwistedSpace G X) (C : TwistedSpace M Y) (P : ParabolicChart B C)
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure],
    P.Iwasawa dg dm → ∀ (p : Y) (A : Subgroup M) (H : Subgroup G)
    (l : OrbitMeasure dm A) (r : OrbitMeasure dg H)
    (e : A ≃ₜ* H), (∀ a : A, (e a).val = P.i a.val) → MeasurePreserving e l.dh r.dh →
    ∀ (hl : A ≤ C.centralizer p) (hr : H ≤ B.centralizer (P.j p))
      (a : ℝ≥0) (dG dM : ℂ), P.Jacobian p a → dG = dM * (P.root p : ℂ) * (a : ℂ) →
    ∀ (ω : G →* ℂˣ), Continuous (fun g => (ω g : ℂ)) → P.U ≤ ω.ker →
    ∀ f : SchwartzBruhat X, Integrable (weightedOrbit B (P.j p) hr ω f) r.ν →
      dM * orbital C p hl l (ω.comp P.i.toMonoidHom) (P.constant ω f) =
      dG * orbital B (P.j p) hr r ω f

end Langlands.Endoscopy.SimultaneousTransfer
