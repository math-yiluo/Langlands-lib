import Langlands.Endoscopy.Weighted.CommonCentralizer
import Langlands.Endoscopy.Weighted.PinnedLogarithmProof

/-! # The logarithm in smaller Levi coordinates -/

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

/-- The rational representative before applying the corrected embedding. -/
abbrev representative (q : D₀.Classes) : D₀.lower.lie := lieClassPoint Ω D₀.lower.group D₀.x q

/-- Its image in the Lie algebra of the original Levi. -/
def leviVector (i : D₀.Twists) (q : D₀.Classes) : Space D.G :=
  Lie.targetMapLinear ((D₀.model (D₀.z i)).corrected A.right) F
    (Lie.targetMapLinear D₀.shift.face.incl F (D₀.representative q))

theorem levi_exponential (hgeo : DiagramGeometricExpStatement.{0})
    (hb : WaldspurgerGroupBound F D.G) (i : D₀.Twists) (q : D₀.Classes) :
    IsTopNilpotent D.G (D₀.leviVector i q) ∧
    IsLieExponential D.G (D₀.leviVector i q) (D₀.integral.row i q).u := by
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  have : Smooth D.G.X.hom := D.redG.smooth
  apply ((hgeo D.G inferInstance).2.2 D.redG hb).1 _ _ |>.mp
  apply (B₀.parameter.E.graph _ _).mpr
  exact ⟨(D₀.integral.row i q).domain, (D₀.integral.row i q).exp.symm⟩

namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i)

/-- The vector in the ambient connected centralizer. -/
def vector (q : D₀.Classes) : Space N.point.D :=
  Lie.targetMapLinear N.small F (D₀.representative q)

theorem square : N.small ≫ N.point.incl =
    D₀.shift.face.incl ≫ ((D₀.model (D₀.z i)).corrected A.right) ≫ f := by
  rw [small, large, Category.assoc, Category.assoc, N.models.square,
    DiagramIntegralTwist.corrected, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (D₀.model (D₀.z i)).q.hom, (D₀.model (D₀.z i)).square, Category.assoc]

theorem mapped_vector (q : D₀.Classes) :
    Lie.targetMapLinear N.point.incl F (N.vector q) = Lie.targetMapLinear f F (D₀.leviVector i q) := by
  simpa only [vector, Lie.targetMapLinear_comp, LinearMap.comp_apply, leviVector] using
    congrArg (fun k => Lie.targetMapLinear k F (D₀.representative q)) N.square

theorem mapped_unip (q : D₀.Classes) :
    rationalPoints.map f (D₀.integral.row i q).u = N.unip q := by
  apply E.ambient.injective
  rw [unip, E.ambient.apply_symm_apply, ← N.chart.group]
  rfl

/-- Compare the two logarithms after mapping to the ambient group.
The rank and dimension bound for the diagram Levi follows from the
one in the twisted Levi model. -/
theorem ambient_exponential (hgeo : DiagramGeometricExpStatement.{0}) (q : D₀.Classes) :
    IsTopNilpotent G (Lie.targetMapLinear N.point.incl F (N.vector q)) ∧
    IsLieExponential G (Lie.targetMapLinear N.point.incl F (N.vector q)) (N.unip q) := by
  have : Smooth G.X.hom := M₀.isConnectedReductive_ambient.smooth
  obtain ⟨hn, he, hb⟩ := (exponentialNaturality F G).1 D.G f
  obtain ⟨hv, hu⟩ := D₀.levi_exponential hgeo (hb inferInstance M₀.isClosedSubgroup_hom M₀.bound) i q
  rw [N.mapped_vector, ← N.mapped_unip]
  exact ⟨hn _ hv, he _ _ hu⟩

theorem subgroup_log (hgeo : DiagramGeometricExpStatement.{0}) (q : D₀.Classes) :
    IsSubgroupLog N.point.incl (N.unip q) (N.vector q) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have ha : ∀ x, rationalPoints.map (Aut.of N.point.adjoint).asIso.hom x =
      A₀.ad N.point.point x := by
    intro x
    change rationalPoints.map N.point.adjoint.hom x = _
    rw [← rationalPoints.mapEquiv_apply, N.point.mapEquiv_adjoint]
  have hf : IsConnectedFixed (Aut.of N.point.adjoint) N.point.incl :=
    ⟨inferInstance, N.point.fixed, N.point.fix, identityComponentι N.point.fixed,
      N.point.represents, inferInstance, rfl⟩
  obtain ⟨hc, _, _, _, _, ⟨Z₁, hz, -⟩, hall⟩ := (jordanLogarithm F G
    M₀.isConnectedReductive_ambient M₀.bound A₀ _ _ N.point.realization _ _ _ (N.jordan q)
    (Aut.of N.point.adjoint) ha).2.2 _ _ hf
  have : IsClosedImmersion N.point.incl.hom.hom.left := hc
  have : Mono N.point.incl.hom.hom := Over.mono_of_mono_left _
  obtain ⟨hn, he, -⟩ := hall _ hz
  have hu := (localExponential F G M₀.isConnectedReductive_ambient M₀.bound).2
    (N.unip q) (N.jordan q).unipotent
  have heq : N.vector q = Z₁ := Lie.targetMapLinear_injective N.point.incl F
    (hu.unique (N.ambient_exponential hgeo q) ⟨hn, he⟩)
  exact heq.symm ▸ hz

end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
