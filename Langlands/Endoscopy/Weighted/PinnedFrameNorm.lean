import Langlands.Endoscopy.Weighted.FrameAmbientTransport
import Langlands.Endoscopy.Weighted.DiagramNormCoordinates
import Langlands.Endoscopy.Weighted.PinnedFrameOrigin
import Langlands.Endoscopy.Weighted.DiagramSplittingStage

/-! # The quotient norm diagram on the tori of a surviving frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
open RationalLie GeometricLie ActionOrbital CentralProjection
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  {R : K.Descent i} {H : R.Covers} (V₀ : H.Bases)

namespace Descent.Covers.Bases
variable {m₀ a₀ h₀ b₀ g₀ : DiagramPinned F (SeparableClosure F)}
  {L₀ : DiagramLieData m₀ a₀ h₀ b₀ g₀}
  {I₀ : DiagramInnerData L₀ V₀.pair.p}
attribute [local instance] DiagramFrame.affineU DiagramFrame.affineW DiagramFrame.affineS
local notation "Ω" => SeparableClosure F
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

/-- Place the actual connected fixed torus on the lower pinned torus. -/
structure FixedTorus where
  coord : V₀.pair.n.datum.X ≃+ characterLattice ((𝕋).obj Q.W)
  realize : DiagramTorusRealization (S := Q.W) V₀.pair.n coord
  image : realize.j = R.placement.torus

theorem exists_fixedTorus : Nonempty V₀.FixedTorus := by
  obtain ⟨a, c, hc⟩ := DiagramIsogenyExp.exists_conjugatesTori R.placement.torus
    V₀.pair.n.pin.inclusion R.placement.lower.red R.placement.maximal V₀.pair.n.maximal_ground
  exact ⟨characterLattice.congr c.symm,
    ⟨_, R.placement.maximal.2.1.mono_overHom, a, c, hc, fun _ => rfl⟩, rfl⟩

variable {V₀}
  {R₀ : DiagramRootChart I₀.lattice (SeparableClosure F) Q.U}

/-- The compatible choices of conjugation on the two tori of the frame.
The equality is in the geometric cocharacter lattice. -/
structure Comparison (I₀ : DiagramInnerData L₀ V₀.pair.p)
    (R₀ : DiagramRootChart I₀.lattice Ω Q.U) where
  ambient : I₀.AmbientTransport V₀.pair.n V₀.pair.t H.base.cover
  source : DiagramTorusRealization (S := Q.U) m₀ R₀.coord
  fixed : V₀.FixedTorus
  square : ∀ y, ambient.e.coweightEquiv.symm y ≫ fixed.realize.c.inv ≫
    (𝕋).map (Additive.ofMul (Q.w ≫ Q.π)) ≫ source.c.hom = L₀.T.π (L₀.C.g y)

namespace Comparison
variable (B : Comparison (V₀ := V₀) I₀ R₀)

abbrev extension := B.ambient.extension V₀.pair.lower.chamber
abbrev shift := V₀.pair.shift B.extension

theorem norm : B.shift.NormCoordinates (Q.w ≫ Q.π) R₀.coord B.fixed.coord :=
  (B.shift.norm_iff B.fixed.realize B.source).mpr B.square

theorem central : B.shift.CentralOver (R.placement.lower.f ≫ (H.attached i).large) :=
  B.ambient.centralOver V₀.pair.lower.chamber (V₀.pair.cover.matchedRoots V₀.pair.here)
    (V₀.pair.aligned.ambient V₀.pair.here) V₀.pair.projects

variable {N : Type} [NormedField N] [Algebra F N] [Algebra N (SeparableClosure F)]
  [IsScalarTower F N (SeparableClosure F)] [IsGalois F N]
  {hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj Q.U).toGrp}
  (t : DiagramTorusMatch (R₀.descend hs)) (hy : K.log.Y = t.X)

include hy in
theorem lower_mem : R.placement.lower.x ∈ stableToralClass V₀.pair.n.pin
    (B.shift.point t.barDerived t.barCenter t.ambientCenter) := by
  have hq : Lie.targetMapLinear (Q.w ≫ Q.π) F (K.log.norm.j K.log.Y) = t.X := by
    rw [← K.log.norm.forward, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hy]
  have h := B.shift.norm_mem t B.norm B.fixed.realize _ hq
  rw [B.fixed.image] at h
  rw [← R.placement.parameter_eq]
  exact h

include hy in
theorem toral : V₀.ToralMatch B.extension t := by
  refine ⟨B.lower_mem t hy, fun Z hZ => ?_⟩
  exact B.shift.ambient_central _ (H.attached i).reductive B.central t.ambientCenter hZ

variable [CharZero N] [IsUltrametricDist N] [CompleteSpace N] [FiniteDimensional F N]
  (hb : IsQuasiSplit b₀.group)

def finiteShift : t.FiniteShift B.shift (Lie.targetMapLinear B.source.j F t.X) :=
  t.realizedShift B.source B.shift hb

include hy in
theorem matched : V₀.Matches (B.finiteShift t hb) :=
  (V₀.toral_iff _).mp (B.toral t hy)

def pinned (hy : K.log.Y = t.X) (hb : IsQuasiSplit b₀.group) :=
  V₀.pinnedShift (B.finiteShift t hb) (B.matched t hy hb)

include hy hb in
theorem adjoints (ext : PinnedLeviExtensionStatement) (hl : H.Levels) :
    Nonempty (H.AdjointFamily (B.pinned t hy hb)) :=
  V₀.adjoints _ (B.matched t hy hb) ext hl

open Nonstandard
attribute [local instance] DiagramOriginalDirection.affineH DiagramOriginalDirection.finiteH

variable (ε : rationalPoints Q.U.toGrp)
  (hroots : HasDiagramCentralizerRoots I₀.lattice (R₀.point ε))
  (hreg : DiagramGroupRegular I₀.lattice (R₀.point (ε * K.log.u)))

def geometric (bound : WaldspurgerGroupBound F D.H)
    (hroots : HasDiagramCentralizerRoots I₀.lattice (R₀.point ε))
    (hreg : DiagramGroupRegular I₀.lattice (R₀.point (ε * K.log.u))) :
    DiagramGeometricMatch R₀ where
  bound := bound.of_closedSubgroup Q.maxU.2.1
  ε := ε
  X := K.log.Y
  g := K.log.u
  nilpotent := K.log.nilpotent
  exponential := K.log.exponential
  roots := hroots
  regular := hreg

include B hroots hreg hb in
theorem exists_pinned (bound : WaldspurgerGroupBound F D.H)
    (ext : PinnedLeviExtensionStatement) (hl : H.Levels) :
    ∃ Z : Attached.PinnedShift R.placement.lower H.base,
      Z.M.RationalChamber ∧ Z.shift.n.RationalChamber ∧ Z.shift.D.Based ∧ Z.Integral ∧
        Nonempty (H.AdjointFamily Z) := by
  obtain ⟨N₁, _, _, h₁⟩ := Cover.CommonSplittingField.exists_intermediateField
    (K := SeparableClosure F) Q.U Q.maxU.1
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := spectralNorm.normedField F N₁
  let := spectralNorm.normedAlgebra F N₁
  let : IsUltrametricDist N₁ := IsUltrametricDist.of_normedAlgebra F
  let : CompleteSpace N₁ := FiniteDimensional.complete F N₁
  let M := geometric ε bound hroots hreg
  let u := (M.descend h₁ (continuous_algebraMap F N₁)).toMatch L₀.first L₀.second
  exact ⟨B.pinned u rfl hb, V₀.pair.aligned.upper_chamber, V₀.pair.lower.chamber,
    V₀.pair.based B.extension, V₀.integral _ (B.matched u rfl hb), B.adjoints u rfl hb ext hl⟩

end Comparison
end Descent.Covers.Bases
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
