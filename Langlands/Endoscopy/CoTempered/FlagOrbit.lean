import Langlands.Endoscopy.CoTempered.FlagCalibration

/-! # Compact orbit volumes of the rational flag integrals -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Aubert.General Plancherel.StandardIntertwining
open OrderedSubgroupFactorization Haar QuotientIntegration

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace StandardIntegral
universe g r m
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] {D E : Parabolic G} {w : Lift D E}
  {π : SmoothRep.{0,g,r} ℂ D.M} (J : StandardIntegral w π)

/-- The image of the compact open subgroup in the quotient before
conjugating the second flag. -/
def orbit (w : Lift D E) (K : OpenSubgroup G) : Set (QuotientSpace (U := D.N) w.pullback.N) :=
  compactOpenQuotientOrbit (D.N.subgroupOf w.pullback.N)
    (compactOpenPreimage K w.pullback.N.subtype w.pullback.closed.isClosedEmbedding_subtypeVal)

def OrbitMass (K : OpenSubgroup G) (c : ℝ≥0) : Prop :=
  let _ := J.measurable
  J.ν (orbit w K) = c ∧ ∀ z : w.pullback.N,
    MeasurePreserving (rightTranslate (D.N.subgroupOf w.pullback.N) z) J.ν J.ν

variable {N L : Subgroup G} [LocallyCompactSpace N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {K : OpenSubgroup G} {c : ℝ≥0} {σ : SmoothRep.{0,g,m} ℂ L} {t : π →ₗ[ℂ] σ}

/-- Use the canonical parametrization of either Weyl quotient. -/
def ofOrbit {P M : Subgroup G} {O : OuterParabolic P M N} (R : Reflection O)
    (hw : w.rep = R.w) (hrad : (D.N = N ∧ E.N = N) ∨ (D.N = R.fine.N ∧ E.N = R.fine.N))
    (hN : N ≤ E.N) (hc : c ≠ 0) (H : J.OrbitMass K c)
    (hm : μ {u : N | Quotient.mk _ (back w hN u) ∈ orbit w K} = c)
    (φ : D.M →* L) (hφ : Continuous φ)
    (ht : ∀ x v, t (π.representation x v) = σ.representation (φ x) (t v)) :
    J.Radical μ σ t := by
  let := J.measurable
  let := J.borel
  letI : MeasurableSpace w.domain := _root_.borel _
  letI : BorelSpace w.domain := ⟨rfl⟩
  let q := (R.chart hw hrad hN).choose
  have hq := (R.chart hw hrad hN).choose_spec
  refine Radical.ofMass J μ hN q hq H.2 (S := orbit w K) ?_ ?_ ?_ (hm.trans H.1.symm) φ hφ ht
  · exact (isOpen_compactOpenQuotientOrbit _ _).measurableSet
  · rw [H.1]
    exact ENNReal.coe_ne_zero.mpr hc
  · rw [H.1]
    exact ENNReal.coe_ne_top

end StandardIntegral
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)}

open BlockOrders
universe w

open Reversal
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
open OrderedSubgroupFactorization Haar QuotientIntegration

namespace FlagSeries
attribute [local instance] affine finiteType monoSplit monoFactor
  FlagCompact.quotientMeasurable FlagCompact.quotientBorel
variable {X Y : FlagSeries.{u,v} G b k} {C : FlagCompact G} {hG : IsConnectedReductive G}
  {f : X.Move Y C} (e : Fin k → ℝ) (step : DiagramStep labels e s t)
  (ha : X.π.IsAdmissible) (hl : X.π.HasFiniteLength)

/-- The integral obtained by rational continuation starts with the
prescribed compact mass and a right invariant quotient measure. -/
theorem OrderedEdge.orbitMass (d : OrderedEdge hG labels f s t)
    (z : (d.integral e step ha hl).Ω) :
    ((d.integral e step ha hl).J z).OrbitMass C.K d.data.mass := by
  let A := (X.series C).D.N
  let B := f.change.w.pullback.N
  have hA : IsClosed (A : Set (rationalPoints G)) := (X.series C).D.closed
  have hB : IsClosed (B : Set (rationalPoints G)) := f.change.w.pullback.closed
  have h₁ := FlagCompact.radical_cover X.r
    X.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom (Z := A) rfl
  have h₂ := FlagCompact.radical_cover d.data.r'
    Y.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom (Z := B)
    (FlagCompact.change_radical X.r Y.r C f.g f.i f.hi X.δ Y.δ f.hδ X.π Y.π f.E)
  let := sourceIntersectionHaar_rightInvariant_of_cover C.K C.compact A B hA hB h₁
  exact ⟨flagVolume_orbit C.K C.compact A B hA hB h₁ h₂ d.data.mass,
    (flagVolume_compatible C.K C.compact A B hA hB h₁ h₂ d.data.mass d.data.nonzero).right_invariant⟩

end FlagSeries

namespace FlagTorus.Frame.Rectangle
variable {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

local notation "Q₀" => FlagRanks.Pair.bottom labels e pos inj

theorem bottom_mass (z : H.diagram.bottom.Ω) :
    (H.diagram.bottom.J z).OrbitMass C.K H.base.mass := by
  have ha := B.admissible hG (Q₀).source D.δ π H.admissible
  have hl := B.finiteLength hG (Q₀).source D.δ π H.length
  exact (across C (Q₀) H.bottom H.base).orbitMass e (.inr ⟨rfl,rfl⟩) ha hl z

universe m n
variable {P L U : Subgroup (rationalPoints G)} {O : OuterParabolic P L U} {R : Reflection O}

theorem bottom_incl (hr : H.diagram.wP₀.D.N = R.fine.N) : U ≤ H.diagram.wP₀.D.N := by
  rw [hr]
  exact NestedParabolic.unipotent_le R.fine.radical

variable [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U]
  (ν : Measure U) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {J : H.diagram.upper.Images e} {p : ℂ}
  (T : ChamberCoordinates.{u,v,m,n} J.diagram R p)

/-- Identify the lower integral from the measure of a subset of the
maximal radical and the coefficient action in chamber coordinates. -/
def bottomRadical (hz : H.diagram.P₀.χ (exponents b e p) ∈ H.diagram.bottom.Ω)
    (hw : D.g = R.w) (hl : H.diagram.P₀.D.N = R.fine.N) (hr : H.diagram.wP₀.D.N = R.fine.N)
    (hm : ν {u : U | Quotient.mk _ (StandardIntegral.back H.diagram.bottom.change.w
      (H.bottom_incl hr) u) ∈ StandardIntegral.orbit H.diagram.bottom.change.w C.K} = H.base.mass)
    (φ : H.diagram.P₀.D.M →* R.fine.M) (hφ : Continuous φ)
    (ht : ∀ x v, T.left ((H.diagram.P₀.twisted (exponents b e p)).representation x v) =
      T.σ.representation (φ x) (T.left v)) :
    (H.diagram.bottom.J ⟨_,hz⟩).Radical ν T.σ T.left := by
  let : SecondCountableTopology U :=
    (_root_.Topology.IsEmbedding.subtypeVal (p := fun x : rationalPoints G => x ∈ U)).secondCountableTopology
  exact StandardIntegral.ofOrbit _ ν R hw (.inr ⟨hl,hr⟩) (H.bottom_incl hr) H.base.nonzero
    (H.bottom_mass _) hm φ hφ ht

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
