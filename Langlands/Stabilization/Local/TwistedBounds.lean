import Langlands.Stabilization.Local.TwistedArthur
import Langlands.Stabilization.Local.TwistedLift

/-! # Parameter support of the two compact terms in the link formula -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {T : Type} [TopologicalSpace T]
  {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]

/-- The bottom Levi inside one of the ambient groups in the compact recursion. -/
structure AmbientChart (L : SourceLevi X M) (P : OrbitParameter M.α T)
    (G : SourceSpace F) where
  levi : SourceLevi G M
  regular : L.L.regular ⊆ levi.L.regular
  data : ArthurData.{v} levi
  U : Type
  [top : TopologicalSpace U]
  param : OrbitParameter G.α U
  map : T → U
  compact : ∀ K, IsCompact K → IsCompact (map ⁻¹' K)
  factor : ∀ p : levi.L.regular,
    param.value (levi.L.ambient p).val = map (P.value p.val.val)

/-- Support of the compact stable rows before summation over ambient parameters. -/
def StableRowSupport {e : LocalWeightedDatum M (WeilAt F)} (A : AmbientTransfers X e)
    (R : A.Rows) : Prop :=
  ∀ j f, ∃ Ω : Set (rationalPoints e.Y.H), IsCompact Ω ∧
    ∀ (d : stableGeom e.Y) (O : Set (rationalPoints e.Y.H)), StableSupport e.Y d O →
      Disjoint O (saturation (Conjugators (rationalTwist e.Y.θ)) Ω) → R j d f = 0

structure BoundData {G : N → SourceSpace F} (S : LinkData C (fun g => chart (G g)))
    (P : OrbitParameter M.α T) where
  ambient : ∀ g, AmbientChart.{v} L P (G g)
  weighted : ∀ p g f,
    S.J p g f = (ambient g).data.integral ⟨p.val, (ambient g).regular p.property⟩ f
  labels : LeviParameters C.E P
  compactRows : C.E.rows
  stable : ∀ i, StableRowSupport (C.E.ambient i) (compactRows i)
  individual : ∀ i, ∀ d ∈ stableGeom (C.E.levi i).Y,
    S.individual i d = (C.E.ambient i).individual (compactRows i) d

open MeasureTheory QuotientIntegration HarmonicAnalysis in
attribute [local instance high] TwistedSpace.quotientMeasurableSpace in
attribute [local instance] TwistedSpace.quotientBorelSpace in
def TwistedBoundsStatement : Prop :=
  (∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
     [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
     {L : SourceLevi X M} (D : ArthurData.{v} L),
     (∀ (p : L.L.regular) (g : rationalPoints X.G),
       Endoscopy.Weighted.arthurWeight D.volume (D.vertices p (Quotient.mk _ g)) =
         Endoscopy.Weighted.arthurWeight D.volume (D.vertex g)) ∧
     (∀ p f, Integrable (D.integrand p f) (X.D.neutral (L.L.ambient p)).ν) ∧
     (∃ J : L.L.regular → SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] ℂ,
       ∀ p f, J p f = D.integral p f) ∧
     ∀ {T : Type 0} [TopologicalSpace T] {U : Type 0} [TopologicalSpace U]
       (P : OrbitParameter M.α T) (Q : OrbitParameter X.α U) (r : T → U),
       (∀ K, IsCompact K → IsCompact (r ⁻¹' K)) →
       (∀ p : L.L.regular, Q.value (L.L.ambient p).val = r (P.value p.val.val)) →
       ∀ f, ∃ K : Set T, IsCompact K ∧
         ∀ p : L.L.regular, P.value p.val.val ∉ K → D.integral p f = 0) →
  TwistedLiftStatement.{0} → TwistedLinksStatement →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} (S : LinkData C (fun g => chart (G g)))
    {T : Type} [TopologicalSpace T] [ZeroDimensionalSpace T] [T2Space T]
    (P : OrbitParameter M.α T) (_H : BoundData.{v} S P),
    (∀ g f, ∃ K : Set T, IsCompact K ∧
      ∀ p : L.L.regular, P.value p.val.val ∉ K → S.cI p g f = 0) ∧
    (∀ f, ∃ K : Set T, IsCompact K ∧ ∀ W : Set T, W.Finite → Disjoint W K →
      ∀ δ ∈ sourceGeom M, δ ∈ (sourceTests M.d P).supported W → S.cIE δ f = 0) ∧
    (∀ f, ∃ K : Set T, IsCompact K ∧ ∀ p : L.L.regular, P.value p.val.val ∉ K →
      S.cI p ⊤ (S.top f) = 0 ∧ S.cIE (M.tests.eval p.val) f = 0) ∧
    ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
      (A : Coordinates M Y) (B : Coordinates X Z) (b : Y → T),
      (∀ K, IsCompact K → IsCompact (b ⁻¹' K)) →
      (∀ p : L.L.regular, b (A.index p.val) = P.value p.val.val) →
      Epsilon.Away (chart M) X.tests A.index B.index (exceptional t B.P.value) L.L.regular
        C.invariant.integral (C.E.integral C.stable) (S.ordinaryTheta - S.endoscopicTheta)

end Langlands.Stabilization.Local.Twisted
