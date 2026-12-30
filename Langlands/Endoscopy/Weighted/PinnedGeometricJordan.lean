import Langlands.Endoscopy.Weighted.PinnedFullRamification
import Langlands.Endoscopy.Weighted.DiagramFramePinTorus
import Langlands.Endoscopy.Weighted.DiagramOrbitFixed
import Langlands.Endoscopy.Weighted.DiagramRootInflation

/-! # Matching the two connected centralizers at a geometric Jordan point -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular) (hp : D.HasPinning)
  (row : W.Row j) (hn : D.HasRootNorms) (p : DiagramOriginalPosition T)
local notation "γ₀" => W.point (P.L.q j.val)
open Nonstandard GeometricLie DiagramOriginalDirection
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace JordanPinning
variable {W j} {Q : DiagramJordan D (W.point (P.L.q j.val))} {M : DiagramPinned F (SeparableClosure F)}
  (B : W.JordanPinning j Q M)

/-- Place the geometric torsion point in the frame of a specified match at
 the chosen representative. Lift its reference coordinate to the original torus. -/
structure Placement (B : W.JordanPinning j Q M) (δ : C.O.diagramLocus γ₀) where
  fibre : RegularDiagramFibre C.O γ₀
  frame : DiagramFrame D
  joins : frame.Joins C.O (MulAut.conj B.y γ₀) δ.val
  torus : frame.PinTorus (Q.conjugate fibre (W.rational _) B.y B.rational) M B.incl
  ν : affinePoints D.T.toGrp 𝔸
  image : diagramExtensionPoints D.ξ ν =
    diagramExtensionPoints (CommGroupScheme.groupHom frame.d.hom) torus.t

include hp hn row in
theorem exists_placement (δ : C.O.diagramLocus γ₀) : Nonempty (B.Placement δ) := by
  obtain ⟨f⟩ := W.regular_of_match j row ⟨_, (W.rowPoint j hp row δ).property⟩
  have hδ : δ.val ∈ C.O.diagramLocus (MulAut.conj B.y γ₀) := by
    rw [f.locus_conj B.y diagramRemoval diagramExistence diagramGeometricClass hp
      hp.fixedRegularDirection (W.rational _) B.rational]
    exact δ.property
  obtain ⟨R, hR⟩ := hδ
  obtain ⟨U₁⟩ := DiagramFrame.exists_pinTorus
    (Q.conjugate f (W.rational _) B.y B.rational) M B.incl (D.bounds_of_norms T hn).2
    hR B.α B.action B.fixed
  obtain ⟨ν, hν⟩ := D.quotient.1 (diagramExtensionPoints (CommGroupScheme.groupHom R.d.hom) U₁.t)
  exact ⟨f, R, hR, U₁, ν, hν⟩

variable {B} {δ : C.O.diagramLocus (W.point (P.L.q j.val))} (U₁ : B.Placement δ)

theorem Placement.value (χ : M.datum.X) :
    diagramCharacterValue (characterLattice.congr U₁.torus.reference.d χ)
      (diagramExtensionPoints D.ξ U₁.ν) = ((U₁.torus.values χ).toMul : Ω) := by
  rw [U₁.image, ← DiagramReferenceRegular.pull, characterLattice.congr_apply]
  change diagramCharacterValue (U₁.frame.d.hom ≫ (U₁.frame.d.inv ≫ U₁.torus.c.hom) ≫ χ)
    U₁.torus.t = _
  rw [Category.assoc U₁.frame.d.inv, U₁.frame.d.hom_inv_id_assoc]
  unfold diagramCharacterValue
  erw [Lie.characterValue_comp]
  change _ = (Lie.characterValue χ (rationalCoeffEquiv Ω _ U₁.torus.point) : Ω)
  rw [DiagramFrame.PinTorus.point, rationalCoeffEquiv_map, affinePointsTarget_apply]
  rfl

end JordanPinning

variable {n : ℕ} {X : Type u}
  {S : SurvivingClasses P j (fun _ : Fin n => X)} {y : Fin n}
  {A₁ : ExponentialPosition J L S y}
  (s : (p.original J.action).datum.Y →+ Additive ℂˣ)

/-- A matching frame with the original and quotient coordinates of the Lie
 diagram and a realization of its twisted centralizer over the geometric field. -/
structure GeometricJordan (Q : DiagramJordan D γ₀) (R₁ : A₁.FullTransfer) where
  pin : W.JordanPinning j Q A₁.shift.m
  δ : C.O.diagramLocus γ₀
  place : pin.Placement δ
  coord : (p.original J.action).OrbitCoordinates A₁.shift.I.maps
  quotient : ∀ χ, coord.d χ = characterLattice.congr place.torus.reference.d χ
  parameter : coord.Parameters s R₁.chart.q.s
  fixed : coord.FixedEmbedding A₁.shift.I.lattice place.ν

namespace GeometricJordan
variable {W j p s} {Q : DiagramJordan D (W.point (P.L.q j.val))} {R₁ : A₁.FullTransfer}
  (B : W.GeometricJordan j p s Q R₁)
  (he : (p.original J.action).ReferenceEndoscopy s) (hs : DiagramTwistedSupportStatement)

include he in
theorem first : HasDiagramFirstRoots A₁.shift.I.lattice B.place.torus.values R₁.chart.q.s := by
  apply B.coord.firstRoots (R₁.chart.R.inflate Ω R₁.chart.m.split) he B.parameter R₁.chart.based
  intro χ
  rw [B.quotient]
  exact B.place.torus.root_iff χ

include hs in
theorem ambient : HasDiagramCentralizerRoots A₁.shift.I.lattice B.place.torus.values := by
  apply B.fixed.roots (p.lift J.action) hs
  intro _ χ _
  rw [B.quotient]
  exact B.place.value χ

include B he hs in
theorem neutral_iff (i : A₁.M.datum.I) :
    R₁.chart.target.T.dualPoint R₁.chart.q.s (Multiplicative.ofAdd (A₁.M.datum.datum.coroot i)) = 1 ↔
      ∃ k, R₁.chart.target.C.MatchesRoot i k := by
  let := sepClosureNormedField F
  exact (R₁.chart.target.c.inflate Ω R₁.chart.m.split).neutral_iff R₁.chart.fold
    (B.ambient hs) (B.first he) i

include B he hs in
theorem neutral : R₁.chart.target.NeutralRoots := fun i => (B.neutral_iff he hs i).mp

end GeometricJordan
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
