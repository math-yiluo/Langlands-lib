import Langlands.Endoscopy.Weighted.CommonLogarithm
import Langlands.Endoscopy.Weighted.DiagramCentralizerFaceProof
import Langlands.GroupScheme.Dynamic.CommutingRefinements
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.RelativeLevi.DynamicProof
import Langlands.GroupScheme.Rational.ParabolicLeviIntersectionReduction
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit

/-! # The smaller Levi in the connected centralizer -/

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
set_option maxHeartbeats 1200000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}

namespace Attached
open GroupScheme.RepresentedParabolicLeviIntersection
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i)

/-- The dynamic centralizer of the first cocharacter is the whole
neutral Levi centralizer in the coordinates of the diagram. -/
theorem large_centralizer :
    ∃ ν : cocharacterLattice N.models.model.torus,
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ N.models.model.t)).IsRepresentedBy
        N.large := by
  obtain ⟨ν, -, -, -, -, hz⟩ := diagramCentralizerFace M₀ N.point N.models.model
  have hf : IsConnectedFixed N.point.leviAdjoint (D₀.model (D₀.z i)).j := by
    rw [N.adjoint]
    exact (D₀.model (D₀.z i)).fixed
  have hm := hz _ hf _ N.models.square
  let e := A.right ≪≫ (D₀.model (D₀.z i)).q
  change ∃ ν : cocharacterLattice N.models.model.torus,
    (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ N.models.model.t)).IsRepresentedBy
      (e.hom ≫ N.models.incl)
  refine ⟨ν, ?_, (SubgroupFunctor.range_iso_comp e _).trans hm.2⟩
  have : Mono N.models.incl.hom.hom := hm.1
  rw [Grp.comp_hom_hom]
  infer_instance

/-- An ambient parabolic whose Levi inclusion is the actual map of the
smaller group. Its defining cocharacter refines the first one. -/
structure Face where
  ν : cocharacterLattice N.models.model.torus
  ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ N.point.D
  refines : Dynamic.IsCommutingRefinement (CommGroupScheme.groupHom ν ≫ N.models.model.t)
    ((CommGroupScheme.groupHom D₀.shift.face.cochar ≫ n.pin.inclusion) ≫ N.large) ψ
  centralizer : (Dynamic.centralizer ψ).IsRepresentedBy N.small
  parabolic : GroupScheme (Spec (CommRingCat.of F))
  incl : parabolic ⟶ N.point.D
  levi : D₀.lower.group ⟶ parabolic
  represents : (Dynamic.parabolic ψ).IsRepresentedBy incl
  isParabolic : IsRelativeParabolicSubgroup incl
  isLevi : IsRelativeLeviSubgroup levi
  comp : levi ≫ incl = N.small

theorem exists_face : Nonempty N.Face := by
  have hD : IsConnectedReductive N.point.D := IsConnectedReductive.of_iso
    N.models.model.model.genericIso.symm (N.models.model.reductive.isConnectedReductive_algebraMap F)
  have : Smooth N.point.D.X.hom := hD.smooth
  have : IsSeparated N.point.D.X.hom := hD.isSeparated
  obtain ⟨ν, hz⟩ := N.large_centralizer
  have : Mono N.large.hom.hom := hz.1
  let χ := CommGroupScheme.groupHom ν ≫ N.models.model.t
  let τ := CommGroupScheme.groupHom D₀.shift.face.cochar ≫ n.pin.inclusion
  have hτ : SubgroupFunctor.range (τ ≫ N.large) ≤ Dynamic.centralizer χ :=
    (range_comp_le τ N.large).trans hz.2.le
  obtain ⟨ψ, hψ⟩ := Dynamic.exists_commuting_refinement _ _ hτ
  have hsmall : (Dynamic.centralizer ψ).IsRepresentedBy N.small := by
    have he : SubgroupFunctor.range D₀.shift.face.incl =
        (Dynamic.centralizer (τ ≫ N.large)).comap N.large := by
      rw [← torusCentralizer_gm_eq_dynamicCentralizer, torusCentralizer_comp_comap_of_mono,
        torusCentralizer_gm_eq_dynamicCentralizer]
      exact D₀.shift.face.centralizer.2
    constructor
    · have := D₀.shift.face.centralizer.1
      rw [small, Grp.comp_hom_hom]
      infer_instance
    · rw [small, range_comp_eq_inf_of_range_eq_comap _ _ he, hψ.2.1, hz.2]
  have hp := Dynamic.Affine.isRepresentedBy_parabolicHom ψ
  have hu := Dynamic.Affine.isRepresentedBy_unipotentHom ψ
  obtain ⟨hr, -, hl⟩ := dynamicRelativeLevi _ _ _ _ _ ψ _ _ _ hD.isReductive hp hu hsmall
  have hle := hsmall.2.le.trans (Dynamic.centralizer_le_parabolic ψ)
  let l := hp.factorHom N.small hle
  have he : l ≫ Dynamic.Affine.parabolicHom ψ = N.small := hp.factorHom_comp _ _
  exact ⟨ν, ψ, hψ, hsmall, _, _, l, hp, hr, hl l he, he⟩

/-- Good position means that the chosen integral torus factors through
the smaller Levi. -/
def Fits : Prop := SubgroupFunctor.range N.models.model.t ≤ SubgroupFunctor.range N.small

/-- It suffices to align the integral torus in the large centralizer
with the pinned torus. Every standard face then contains it. -/
theorem fits_of_torus (t : N.models.model.torus.toGrp ⟶ n.pin.torus.toGrp)
    (ht : N.models.t = t ≫ n.pin.inclusion ≫ A.right.hom ≫ (D₀.model (D₀.z i)).q.hom) :
    N.Fits := by
  have hle := range_le_centralizer_groupHom_comp n.pin.inclusion D₀.shift.face.cochar
  let l := D₀.shift.face.centralizer.factorHom _ hle
  have hl : l ≫ D₀.shift.face.incl = n.pin.inclusion :=
    D₀.shift.face.centralizer.factorHom_comp _ _
  have he : N.models.model.t = (t ≫ l) ≫ N.small := by
    rw [← N.models.torus, ht, small, large, Category.assoc t l, ← Category.assoc l, hl]
    simp only [Category.assoc]
  rw [Fits, he]
  exact range_comp_le _ _

/-- Retain the specified models and torus in the centralizer Levi. -/
def Face.toLevi {N : D₀.Attached M₀ E i} (P₀ : N.Face) (ht : N.Fits) :
    CentralizerLevi N.models.model where
  R := D₀.lower.group
  affine := inferInstance
  parabolic := P₀.parabolic
  p := P₀.incl
  l := P₀.levi
  isParabolic := P₀.isParabolic
  isLevi := P₀.isLevi
  tR := P₀.centralizer.factorHom N.models.model.t (ht.trans P₀.centralizer.2.le)
  torus := by rw [P₀.comp, P₀.centralizer.factorHom_comp]
  rM := D₀.shift.face.incl ≫ (D₀.model (D₀.z i)).corrected A.right
  inLevi := by rw [← Category.assoc, P₀.comp, N.square, Category.assoc D₀.shift.face.incl]

end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
