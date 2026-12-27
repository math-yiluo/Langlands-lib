import Langlands.Endoscopy.Weighted.CommonLift
import Langlands.Endoscopy.Weighted.CommonLogarithm
import Langlands.Endoscopy.Weighted.CommonShiftedDiagram
import Langlands.Endoscopy.Weighted.DiagramIntegralWeylProof
import Langlands.Endoscopy.Weighted.FixedTorusCentralizerProof
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.GroupScheme.Rational.TorusCentralizerMaximalSplit

/-! # Lifting the covering Levi to the simply connected cover of the full group -/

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
set_option maxHeartbeats 1600000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}
namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i) (J : D₀.Refined)
namespace CoverMap
variable {N} (U₁ : N.CoverMap)

variable {C₀ H₀ : GroupScheme (Spec (CommRingCat.of F))} {δ : H₀ ⟶ G} {π : C₀ ⟶ H₀}
  (h₀ : IsSimplyConnectedDerivedCover δ π)

/-- Lift the simply connected cover of the connected fixed group to the
ambient simply connected cover, then restrict to the covering Levi. -/
def ambientLift : D₀.upper.group ⟶ C₀ :=
  U₁.e.hom ≫ U₁.cv.iR ≫ (DiagramIntegralWeylProof.exists_coverLift
    U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected
    (U₁.cv.πD ≫ U₁.cv.d ≫ N.point.incl) h₀).choose

theorem ambientLift_comp : U₁.ambientLift h₀ ≫ π ≫ δ =
    D₀.shift.small.f ≫ D₀.leviMap i ≫ f := by
  rw [ambientLift, Category.assoc, Category.assoc, Classical.choose_spec
    (DiagramIntegralWeylProof.exists_coverLift
      U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected
      (U₁.cv.πD ≫ U₁.cv.d ≫ N.point.incl) h₀)]
  have hc := congrArg (fun u => u ≫ N.point.incl) U₁.comp
  simp only [Category.assoc, N.square] at hc
  rw [leviMap, Category.assoc]
  exact hc

end CoverMap

variable {J} (P₀ : J.toShift.shifted.TorusPlacement (J.schemeInclusion i))

theorem ambientMaximal (M₀ : TwistedLeviModel A₀ U₀ f) : IsMaximalTorus (P₀.t ≫ f) := by
  obtain ⟨S₀⟩ := M₀.nonempty_twistedSplitComponent
  exact P₀.maximal.comp_torusCentralizer M₀.isConnectedReductive_levi _ _
    S₀.centralizer M₀.isClosedSubgroup_hom

include N in
/-- The centralizer of the same lower torus in the full group is still the
torus obtained in the original Levi. -/
theorem ambientCentralizer :
    (torusCentralizer (P₀.s ≫ J.schemeInclusion i ≫ f)).IsRepresentedBy (P₀.t ≫ f) := by
  obtain ⟨W₀⟩ := N.exists_face
  have hc : (torusCentralizer W₀.ψ).IsRepresentedBy N.small := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact W₀.centralizer
  have hr : IsConnectedReductive D₀.lower.group :=
    IsConnectedReductive.of_fieldExtension (K := Ω) D₀.lower.pin.isConnectedReductive
  have hcl := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ W₀.centralizer
  have hs := P₀.lowerMaximal.comp_torusCentralizer hr _ _ hc hcl
  have hf : IsConnectedFixed (Aut.of N.point.adjoint) N.point.incl :=
    ⟨inferInstance, N.point.fixed, N.point.fix, identityComponentι N.point.fixed,
      N.point.represents, inferInstance, rfl⟩
  obtain ⟨m₀, hm, -, hm'⟩ := N.point.finite
  have : Smooth G.X.hom := M₀.isConnectedReductive_ambient.smooth
  have : ConnectedSpace G.X.left := M₀.isConnectedReductive_ambient.connectedSpace
  obtain ⟨T₁, t₁, ht₁, hT₁⟩ := fixedTorusCentralizer F G M₀.isConnectedReductive_ambient
    (Aut.of N.point.adjoint) m₀ hm (CentralizerModelReduction.adjoint_pow_eq_one N.point hm')
    _ _ hf P₀.S _ hs
  rw [Category.assoc, N.square, ← Category.assoc D₀.shift.face.incl] at hT₁
  change (torusCentralizer (P₀.s ≫ J.schemeInclusion i ≫ f)).IsRepresentedBy t₁ at hT₁
  have hi : P₀.intoTorus ≫ P₀.t ≫ f = P₀.s ≫ J.schemeInclusion i ≫ f := by
    rw [← Category.assoc, P₀.intoTorus_comp, Category.assoc]
  let g₁ := hT₁.factorHom (P₀.t ≫ f) (range_le_torusCentralizer_of_factor _ _ _ hi)
  have hg₁ : g₁ ≫ t₁ = P₀.t ≫ f := hT₁.factorHom_comp _ _
  have ht := ambientMaximal P₀ M₀
  have : IsIso g₁ := ht.2.2 T₁ t₁ g₁ ht₁.1 ht₁.2.1 hg₁
  refine ⟨ht.2.1.mono_overHom, ?_⟩
  rw [← hg₁]
  exact (SubgroupFunctor.range_iso_comp (asIso g₁) t₁).trans hT₁.2

/-- Retain both tori and their inclusion while extending the target to the
full ambient group. -/
def ambientPlacement : J.toShift.shifted.TorusPlacement (J.schemeInclusion i ≫ f) where
  S := P₀.S
  s := P₀.s
  lowerMaximal := P₀.lowerMaximal
  stabilizer := P₀.stabilizer
  T := P₀.T
  t := P₀.t ≫ f
  maximal := ambientMaximal P₀ M₀
  centralizer := N.ambientCentralizer P₀

theorem ambientPlacement_into : (N.ambientPlacement P₀).intoTorus = P₀.intoTorus := by
  apply (N.ambientPlacement P₀).centralizer.hom_ext
  rw [ShiftedClass.TorusPlacement.intoTorus_comp]
  change P₀.s ≫ J.schemeInclusion i ≫ f = P₀.intoTorus ≫ P₀.t ≫ f
  rw [← Category.assoc P₀.intoTorus, P₀.intoTorus_comp, Category.assoc]

def ambientTwist (R₀ : P₀.Twist) : (N.ambientPlacement P₀).Twist where
  θ := R₀.θ
  fixed := by rw [ambientPlacement_into]; exact R₀.fixed
  V := R₀.V
  torus := R₀.torus
  ad := R₀.ad

end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
