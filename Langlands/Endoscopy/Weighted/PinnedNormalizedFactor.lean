import Langlands.Endoscopy.Weighted.PinnedAbsoluteFactor

/-! # Hyperspecial comparison at a positioned rational diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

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

/-- The two hyperspecial value conditions, source level, endoscopic
chart and a parameter for the character of the endoscopic group. -/
structure HyperspecialLifts where
  chart : (W.frames hp).diagram.TargetChart
  level : ∀ k : P.M, k.val ∈ P.R.measure.K → k ∈ P.L.U.source.K
  source : P.L.U.source.lift J.base = 1
  target : P.L.U.target.lift chart.origin.val = 1
  W₁ : Type
  U₁ : Type
  V₁ : Type
  [weil : Group W₁]
  [first : CommGroup U₁]
  [second : CommGroup V₁]
  complex : TorusComplex W₁ U₁ V₁
  pairing : TorusComplex.Pairing (ambientComplex Ω (DiagramLevi.TargetChart.choice D)) complex
  z : (W₁ → U₁) × V₁
  parameter : (ambient Ω (DiagramLevi.TargetChart.choice D)).HasParameter chart.char pairing z

variable {W j hp}
namespace HyperspecialLifts
attribute [instance] weil first second
variable (N : W.HyperspecialLifts hp)

theorem source_eq :
    P.L.U.source.lift = ((W.frames hp).model.sourceExtension N.level).value := by
  have hm : P.L.incl J.base ∈ P.R.coset := by
    rw [J.point]
    exact ⟨1, P.R.measure.K.one_mem, P.R.space.one_left _⟩
  exact ((W.frames hp).model.sourceLift_eq_iff N.level hm).mpr N.source

theorem target_eq : P.L.U.target.lift = N.chart.extension.value :=
  (N.chart.lift_eq_iff N.chart.origin.property).mpr N.target

theorem killsCover : N.chart.KillsCover := N.chart.killsCover_of_parameter N.parameter

/-- The factor of every represented pair uses the extensions on the
two model cosets. -/
theorem absoluteFactor_eq (δ : Δ₀) (k : P.L.Diagram)
    (hk : P.L.U.diagram k (P.L.q j.val) (W.leviPoint j hp δ)) :
    W.absoluteFactor j hp δ =
      (P.L.U.adjointFactor k (P.L.P.ad (W.leviPoint j hp δ)) : ℂ) *
      (((W.frames hp).model.sourceExtension N.level).value (W.leviPoint j hp δ) : ℂ) /
      (N.chart.extension.value (P.L.q j.val) : ℂ) := by
  rw [W.absoluteFactor_eq j hp δ k hk, N.source_eq, N.target_eq]

end HyperspecialLifts

variable {Q : DiagramJordan D (W.point (P.L.q j.val))} {Z : W.PositionedDiagram j Q}

namespace PositionedDiagram.Matching
variable (S : Z.Matching hp)
local notation "D₀" => S.descent.covered.matching.twists
local notation "R₀" => S.descent.covered.refined

private theorem exists_class {k K : Type} [Field k] [Field K] [Algebra k K]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
    (x : RationalLie.Space H) : Nonempty (lieClassIndices K H x) :=
  ⟨StableOrbit.rationalClass _ _ ⟨1, by
    rw [one_smul]
    exact (GeometricLie.extend K H x).property⟩⟩

/-- A surviving twist supplies a represented pair, so the regular fibre
needed for changing the target representative is available. -/
theorem regular (i : (D₀).Twists) : Nonempty (RegularDiagramFibre C.O γ₀) := by
  obtain ⟨q⟩ := exists_class (K := Ω) (D₀).lower.group (D₀).x
  obtain ⟨k, hk⟩ := (D₀).family.classes.diagram_source ⟨i,q⟩
  exact W.regular _ ⟨k, _, hk⟩

/-- Both group bounds and the regular fibre are obtained in the same
position as the product. No integrality test on the full argument occurs. -/
theorem scalar_relative (N : W.HyperspecialLifts hp) (hn : D.HasRootNorms)
    {R₁ : (D₀).Refined} {T₁ : CommGroupScheme (Spec (CommRingCat.of F))}
    {C₁ : R₁.toShift.shifted.PinnedChart T₁} {r₀ : C₁.RootConditions} {i : (D₀).Twists}
    (D₁ : R₁.LeviData C₁ r₀ i) :
    (D₁.κ : ℂ) = (D₁.V.pinning r₀).relative := by
  obtain ⟨f⟩ := S.regular i
  have he := D₁.κ_eq_normalizedMultiplier N.level N.chart N.source_eq N.target_eq
  exact (congrArg Units.val he).trans (D₁.V.normalizedMultiplier_eq N.level N.chart r₀
    D₁.source N.killsCover f Z.representative rfl rfl T hn)

/-- Calibration on a common unramified reference gives the normalized
comparison at every ordinary class and every representative of its fibre. -/
theorem calibrated_phi (N : W.HyperspecialLifts hp) (hn : D.HasRootNorms)
    {R₁ : (D₀).Refined} {T₁ : CommGroupScheme (Spec (CommRingCat.of F))}
    {C₁ : R₁.toShift.shifted.PinnedChart T₁} {r₀ : C₁.RootConditions} {i : (D₀).Twists}
    (D₁ : R₁.LeviData C₁ r₀ i) (K : D₁.Calibration) (ω : P.R.G →* ℂˣ)
    (hω : ω.comp P.M.subtype = P.L.ω) :
    D₁.κ = 1 ∧ ∀ (x : (D₀).Classes) (a : (R₁.refinement i).orbit x),
      W.absoluteFactor j hp (S.phi ((R₀).pairEquiv ⟨i,x⟩)) *
        (ω ((R₁.refinement i).transporter x a) : ℂ) = R₁.lieFactor C₁ ⟨x,a⟩ := by
  have h : D₁.κ = 1 :=
    Units.ext ((S.scalar_relative N hn D₁).trans (K.reference.normalized K.realization K.common))
  exact ⟨h, fun x a => (S.compare_phi D₁ ω hω x a).trans
    ((congrArg (fun c : ℂˣ => (c : ℂ) * R₁.lieFactor C₁ ⟨x,a⟩) h).trans (one_mul _))⟩

end PositionedDiagram.Matching
end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
