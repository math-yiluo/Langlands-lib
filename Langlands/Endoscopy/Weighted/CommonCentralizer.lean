import Langlands.Endoscopy.Weighted.AmbientTwist
import Langlands.Endoscopy.Weighted.CommonRefinement

/-! # Ambient centralizers of the common family of twists -/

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

/-- The ambient model at a twist is common to all the ordinary classes. -/
structure Attached (M₀ : TwistedLeviModel A₀ U₀ f) (E : TwistChart U₀ V) (i : D₀.Twists) where
  chart : AmbientTwist B₀.levi M₀ E
  point : CentralizerPoint M₀ (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space)
  origin : E.space point.point = B₀.levi.point (B.conj (D₀.t (D₀.z i).val)⁻¹ Q.point.twist.base)
  adjoint : point.leviAdjoint = (D₀.model (D₀.z i)).δ
  models : AmbientTwist.Models (D₀.model (D₀.z i)) point

theorem exists_attached (hC : AmbientTwist B₀.levi M₀ E) (i : D₀.Twists) :
    Nonempty (D₀.Attached M₀ E i) := by
  let q : D₀.Classes := StableOrbit.rationalClass _ _ ⟨1, by
    rw [one_smul]
    exact (GeometricLie.extend Ω D₀.lower.group D₀.x).property⟩
  obtain ⟨p₀, -, hp, ha⟩ := hC.exists_point (D₀.model (D₀.z i)) (D₀.integral.row i q)
  obtain ⟨t⟩ := hC.exists_models (D₀.model (D₀.z i)) p₀ ha
  exact ⟨hC, p₀, hp, ha, t⟩

namespace Attached
variable {D₀} {i : D₀.Twists} (N : D₀.Attached M₀ E i)

/-- The large neutral Levi centralizer, in the ambient centralizer. -/
def large : n.group ⟶ N.point.D :=
  (A.right.hom ≫ (D₀.model (D₀.z i)).q.hom) ≫ N.models.incl

/-- The standard face in this same centralizer. -/
def small : D₀.lower.group ⟶ N.point.D := D₀.shift.face.incl ≫ N.large

def ambient : rationalPoints N.point.D →* P.R.G :=
  E.ambient.toMonoidHom.comp (rationalPoints.map N.point.incl)

theorem large_factor : N.ambient.comp (rationalPoints.map N.large) = D₀.neutral i := by
  rw [D₀.neutral_factor i, ← N.chart.factor _ N.models]
  ext z
  simp only [ambient, large, MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
    Category.assoc]

theorem small_factor : N.ambient.comp (rationalPoints.map N.small) = D₀.smaller i := by
  rw [smaller, ← N.large_factor]
  ext z
  simp only [small, MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
    Category.assoc]

theorem inclusions (J : D₀.Refined) :
    (J.refinement i).incl.range ≤ D₀.family.classes.N i ∧
      D₀.family.classes.N i ≤ N.ambient.range := by
  refine ⟨J.subgroup i, ?_⟩
  rw [← D₀.neutral_range i, ← N.large_factor]
  rintro _ ⟨z, rfl⟩
  exact ⟨rationalPoints.map N.large z, rfl⟩

/-- Pull the displayed matching point and its unipotent part into the
ambient chart. -/
def delta (_N : D₀.Attached M₀ E i) (q : D₀.Classes) : Y₀ :=
  E.space.symm (D₀.family.classes.ϕ ⟨i,q⟩)

def unip (_N : D₀.Attached M₀ E i) (q : D₀.Classes) : rationalPoints G :=
  E.ambient.symm (B₀.levi.f (D₀.integral.row i q).u)

theorem jordan (q : D₀.Classes) : IsTwistedJordan (residueChar F) A₀ (R.x ∘ E.space)
    (N.delta q) N.point.point (N.unip q) := by
  have hj := (D₀.integral.ambient i q).2
  have horigin : E.space N.point.point =
      B₀.levi.point (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base) := N.origin
  rw [← horigin] at hj
  refine ⟨E.space.injective ?_, E.space.injective ?_, hj.finite, ?_⟩
  · rw [delta, Equiv.apply_symm_apply, E.left, unip, E.ambient.apply_symm_apply]
    exact hj.factor
  · rw [E.right, E.left, unip, E.ambient.apply_symm_apply]
    exact hj.commute
  · have hc : Continuous (fun z => E.ambient.symm z) := E.ambient.symm.continuous
    have hu := (hc.tendsto 1).comp hj.unipotent
    simpa only [IsTopUnipotent, unip, Function.comp_def, map_one, map_pow] using hu

theorem logarithm (h : HasExponentialDecomposition M₀ (R.i.comp E.ambient.toMonoidHom)
    (R.x ∘ E.space)) (q : D₀.Classes) : ∃! Y, IsSubgroupLog N.point.incl (N.unip q) Y := by
  obtain ⟨_, _, hl, _⟩ := (h.2.2.2 _ _ _ (N.jordan q)).2.2 _ _ (h.2.2.1 N.point)
  exact hl

end Attached
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
