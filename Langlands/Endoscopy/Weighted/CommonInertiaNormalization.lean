import Langlands.Endoscopy.Weighted.CommonWallNormalization
import Langlands.Endoscopy.Weighted.CommonStableTarget
import Langlands.Endoscopy.Weighted.DiagramRootEmbedding
import Langlands.Endoscopy.Weighted.LeviInertiaCalibration

/-! # Hyperspecial comparison by inertia on the covering Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof

open CoveringLevi SimultaneousTransfer

namespace Refined
variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (r₀ : C₁.RootConditions) (i : D₀.Twists)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace LeviData
variable {J C₁ r₀ i} (D₁ : J.LeviData C₁ r₀ i)

open groupCohomology
set_option maxRecDepth 7000

/-- A single reduced pinning with its inertial word and torus tests. -/
structure InertiaCalibration where
  reduction : D₁.V.data.Reduction
  [normal : Normal F (C₁.matchedRoots r₀).K]
  [alg : Algebra (C₁.matchedRoots r₀).K Ω]
  [tower : IsScalarTower F (C₁.matchedRoots r₀).K Ω]
  [finiteD : Fintype (C₁.matchedRoots r₀).D.I]
  [finiteG : Fintype (C₁.matchedRoots r₀).G.I]
  coeff : Type
  [group : CommGroup coeff]
  [act : MulDistribMulAction (D₁.reducedPinning reduction).W coeff]
  invariant : H2 (Rep.ofMulDistribMulAction (D₁.reducedPinning reduction).W coeff) →+ Additive ℂˣ
  words : (D₁.reducedPinning reduction).WallPinning invariant
  inertial : words.InertiaData

namespace InertiaCalibration
variable {D₁} (V₀ : D₁.InertiaCalibration)
include V₀

/-- The relative constant on the original ambient square is one. -/
theorem relative : (D₁.V.pinning r₀).relative = 1 := by
  let := V₀.normal
  let := V₀.alg
  let := V₀.tower
  let := V₀.finiteD
  let := V₀.finiteG
  let := V₀.group
  let := V₀.act
  exact (D₁.reduced_relative V₀.reduction).trans V₀.inertial.normalized

theorem scalar : D₁.κ = (P.L.U.target.lift (P.L.q j.val))⁻¹ *
    P.L.U.source.lift (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val)
      (D₀.torsionPoint i).val) := by
  apply Units.ext
  rw [D₁.scalar,V₀.relative,one_mul]

private local instance : IsAffineHom D.H.X.hom := D.redH.isAffineHom

variable (level : ∀ k : P.M, k.val ∈ P.R.measure.K → k ∈ P.L.U.source.K)
  (hs : P.L.incl D₁.o ∈ P.R.coset)
  (T : C.TargetChart) (hk : T.KillsCover) (ht : C.target D₁.o' ∈ unramifiedUnit D.N)
  (U₀ : RegularDiagramFibre O (C.target (P.L.q j.val)))
  {J₀ : DiagramJordan D (C.target (P.L.q j.val))} (V : IntegralRepresentative O J₀)
  (hg : gamma = MulAut.conj V.y (C.target (P.L.q j.val))) (hu : u₀ = V.J.unipotent)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type*} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U' : TwistedUnit A₀}
  {m₀ : D.G ⟶ G} (N : TwistedLeviModel A₀ U' m₀) (hnorm : D.HasRootNorms)

include level hs hk ht U₀ hg hu N hnorm

/-- The integral origins determine the extension values, even when the
original target point is given by a conjugate Jordan decomposition. -/
theorem one : D₁.κ = 1 := by
  obtain ⟨hb,hb'⟩ := D.bounds_of_norms N hnorm
  exact D₁.one_of_relative level hs T hk ht hb hb' U₀ V hg hu V₀.relative

/-- Both sides use the orbit argument of the given refinement. -/
theorem normalized (ω : P.R.G →* ℂˣ)
    (hω : ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy)
    (x : D₀.Classes) (a : (J.refinement i).orbit x) :
    ((ω (D₀.family.classes.g ⟨i,x⟩) : ℂ) * (P.sums j).factor (D₀.family.classes.label ⟨i,x⟩)) *
      (ω ((J.refinement i).transporter x a) : ℂ) = J.lieFactor C₁ ⟨x,a⟩ := by
  rw [D₁.compare ω hω hn x a,V₀.one level hs T hk ht U₀ V hg hu N hnorm,Units.val_one,one_mul]

end InertiaCalibration
end LeviData
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
