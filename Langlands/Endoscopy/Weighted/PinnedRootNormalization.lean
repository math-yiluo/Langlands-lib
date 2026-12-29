import Langlands.Endoscopy.Weighted.PinnedLeviComparison
import Langlands.Endoscopy.Weighted.PinnedAbsoluteProduct
import Langlands.Endoscopy.Weighted.CommonLeviReduction
import Langlands.Endoscopy.Weighted.LeviRootInertia

/-! # Absolute factor on the positioned diagram from reference root subgroups -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
open groupCohomology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {R : MatchedRoots F} (E : MatchedPinning R)

/-- A single presentation of the reduced covering pinning with the
reference root subgroup tests. -/
structure RootCalibration where
  [normal : Normal F R.K]
  [alg : Algebra R.K (SeparableClosure F)]
  [tower : IsScalarTower F R.K (SeparableClosure F)]
  [finiteD : Fintype R.D.I]
  [finiteG : Fintype R.G.I]
  coeff : Type
  [group : CommGroup coeff]
  [act : MulDistribMulAction E.W coeff]
  invariant : H2 (Rep.ofMulDistribMulAction E.W coeff) →+ Additive ℂˣ
  walls : E.WallPinning invariant
  roots : walls.RootInertia

theorem RootCalibration.normalize {E : MatchedPinning R} (c : E.RootCalibration) : E.relative = 1 := by
  let := c.normal
  let := c.alg
  let := c.tower
  let := c.finiteD
  let := c.finiteG
  let := c.group
  let := c.act
  exact c.roots.normalized

end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace GeometricTarget
open CentralProjection Nonstandard RationalLie

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)

local notation "γ₀" => W.point (P.L.q j.val)
variable (hp : D.HasPinning) (row : W.Row j)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))

open Principal TorusAbelianization LocalDuality

variable {W j hp}
variable {Q : DiagramJordan D (W.point (P.L.q j.val))} {Z : W.PositionedDiagram j Q}

namespace PositionedDiagram.Matching
variable (S : Z.Matching hp)
local notation "D₀" => S.descent.covered.matching.twists
local notation "B₁" => S.descent.covered
open CommonTwists GeometricIntegralForms LatticeExponential

variable {R₁ : S.descent.covered.matching.twists.Refined}
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : R₁.toShift.shifted.PinnedChart T₁} (r₀ : C₁.RootConditions)
  {i : S.descent.covered.matching.twists.Twists}
  (P₀ : R₁.toShift.shifted.TorusPlacement (R₁.schemeInclusion i))
  {C₀ H₀ : GroupScheme (Spec (CommRingCat.of F))} {δ : H₀ ⟶ G} {π : C₀ ⟶ H₀}
  (h₀ : IsSimplyConnectedDerivedCover δ π)
variable (b₁ : C₁.LeviMatching ((S.descent.covered.covers.attached i).ambientPlacement P₀)
  h₀ (m := m) (t := P₀.t) rfl)
local notation "V₁" => Attached.CoverMap.fullTorus (P₀ := P₀)
  (U₁ := S.descent.covered.covers.cover i) h₀ b₁


open RootCharacter
set_option maxRecDepth 7200
set_option maxHeartbeats 1400000

variable (source : R₁.SourceParameter i P₀)
  (words : Attached.CoverMap.PinningWords (N := S.descent.covered.covers.attached i)
    (J := R₁) (C₁ := C₁) P₀ h₀ b₁ source.sc)
  (c : (words.reduced (S.descent.covered.covers.cover i) r₀).RootCalibration)
  (N : W.HyperspecialLifts hp) (hn : D.HasRootNorms)
  (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
local notation "R₂" => C₁.matchedRoots r₀
local notation "A₁" => R₁.refinement i

include c in
theorem root_relative : ((V₁).pinning r₀).relative = 1 :=
  (words.relative (S.descent.covered.covers.cover i) r₀).trans c.normalize

include c hn N in
/-- The initial multiplier is one before choosing a class or an orbit. -/
theorem root_scalar (D₁ : R₁.LeviData C₁ r₀ i) (hv : D₁.V = (V₁)) : D₁.κ = 1 := by
  apply Units.ext
  refine (S.scalar_relative N hn D₁).trans ?_
  rw [hv]
  exact S.root_relative (R₁ := R₁) (C₁ := C₁) (i := i)
    r₀ P₀ h₀ b₁ source words c

private theorem normalize_formulas {x y z u t : ℂ} {k : ℂˣ} (hk : k = 1)
    (e : x * y = (k : ℂ) * t) (e' : z * u * y = (k : ℂ) * t)
    (ht : t ≠ 0) (hu : Prop) (h : hu → u = 1) :
    x * y = t ∧ z * u * y = t ∧ (z * y = t ↔ u = 1) ∧ (hu → z * y = t) := by
  rw [hk,Units.val_one,one_mul] at e e'
  refine ⟨e,e',?_⟩
  rw [mul_right_comm] at e'
  have iff₁ : z * y = t ↔ u = 1 := by
    constructor
    · intro he
      rw [he] at e'
      exact mul_left_cancel₀ ht (e'.trans (mul_one _).symm)
    · intro he
      rwa [he,mul_one] at e'
  exact ⟨iff₁,fun a => iff₁.mpr (h a)⟩

include c hn N hω in
/-- The absolute factor and the corrected product at the same orbit.
The type three multiplier can be dropped precisely when it is one. -/
theorem root_comparison (D₁ : R₁.LeviData C₁ r₀ i) (hv : D₁.V = (V₁))
    (x : (D₀).Classes) (a : (A₁).orbit x) :
    let weight := (ω ((A₁).transporter x a) : ℂ)
    let lie := R₁.lieFactor C₁ ⟨x,a⟩
    let prod := (D₁.correctedProduct x : ℂ)
    let sign := typeThreeCorrection (R₂).q.factor
    W.absoluteFactor j hp (S.phi ((B₁).refined.pairEquiv ⟨i,x⟩)) * weight = lie ∧
    prod * sign * weight = lie ∧ (prod * weight = lie ↔ sign = 1) ∧
    ((R₂).UnramifiedDoubled → prod * weight = lie) :=
  normalize_formulas
    (S.root_scalar (R₁ := R₁) (C₁ := C₁) (i := i) r₀ P₀ h₀ b₁ source words c N hn D₁ hv)
    (S.compare_phi (R₁ := R₁) (C₁ := C₁) (r₀ := r₀) (i := i) D₁ ω hω x a)
    (S.corrected_compare (R₁ := R₁) (C₁ := C₁) (r₀ := r₀) (i := i) D₁ ω hω x a)
    (R₁.lieFactor_ne C₁ ⟨x,a⟩) _ ((R₂).typeThree_eq_one)

theorem lie_argument (x : (D₀).Classes) (a : (A₁).orbit x) :
    R₁.lieFactor C₁ ⟨x,a⟩ = C₁.target.orbit.rationalFactor
      ((scOrbitTransporter (A₁).π ((A₁).X x) a)⁻¹ • (A₁).pr ((A₁).X x)) := rfl

end PositionedDiagram.Matching
end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
