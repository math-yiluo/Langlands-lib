import Langlands.Endoscopy.Weighted.CommonShiftedDiagram
import Langlands.Endoscopy.Weighted.DiagramLeviCoverProof

/-! # The common Lie orbit and the rational factors of the Jordan decomposition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie RationalLie StableOrbit GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (i : B.n.group ⟶ G) (A : B.Projection)

omit [CharZero F] [IsAlgClosure F K] in
/-- Conjugation of a covering Lie vector transports the entire shifted vector.
    The fixed central summand introduces no extra conjugation term. -/
theorem shift_smul (g : Points K p.group) (Y : p.lie)
    (hy : g • (extend K p.group X).val = (extend K p.group Y).val) :
    (g ≫ (B.D.f ≫ i).hom.hom) • leviLieTransport K i B.basePoint =
      leviLieTransport K i (B.D.shift B.Z Y) := by
  obtain ⟨_, _, hz⟩ := B.transports
  change adjoint G K (g ≫ (B.D.f ≫ i).hom.hom)
    (lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear i F
      (Lie.targetMapLinear B.D.f F X + B.Z))) =
    lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear i F
      (Lie.targetMapLinear B.D.f F Y + B.Z))
  change adjoint p.group K g (lieKernelMapLinear p.group (Algebra.ofId F K) X) =
    lieKernelMapLinear p.group (Algebra.ofId F K) Y at hy
  rw [Grp.comp_hom_hom, ← Category.assoc, lieKernelMapLinear_targetMapLinear,
    lieKernelMapLinear_targetMapLinear, DiagramLieCoverClass.adjoint_target]
  simp only [map_add, hz.2, lieKernelMapLinear_targetMapLinear,
    DiagramLieCoverClass.adjoint_target, hy]

/-- A single transporter realizes both the projected point upstairs and the
    ambient image of the shifted representative. -/
theorem Projection.exists_transporter (y : B.n.lie) (hy : y ∈ B.locus) :
    ∃ g : Transporter (Points K p.group) (extend K p.group X),
      (extend K p.group (A.pr y)).val = g.val • (extend K p.group X).val ∧
      leviLieTransport K i y = (g.val ≫ (B.D.f ≫ i).hom.hom) • leviLieTransport K i B.basePoint := by
  have hp : A.pr y ∈ rationalStableOrbit (extend K p.group X) := by
    rw [← A.image_eq]
    exact ⟨y, hy, rfl⟩
  obtain ⟨g, hg⟩ := hp
  have hg' : g • (extend K p.group X).val = (extend K p.group (A.pr y)).val := hg
  exact ⟨⟨g, by rw [hg']; exact (extend K p.group (A.pr y)).property⟩, hg.symm,
    (congrArg (leviLieTransport K i) (A.right y hy).symm).trans (shift_smul i g _ hg).symm⟩

end Langlands.Endoscopy.Weighted.ShiftedClass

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

variable (i : D₀.Twists)

/-- A lift in the twisted Levi of the torsion part at the twist. -/
def torsionPoint : {η₁ : P.L.X // P.L.incl η₁ =
    B₀.levi.point (B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base)} := by
  apply Classical.choice
  obtain ⟨_, ⟨u, _, rfl⟩, he⟩ := D₀.integral.unit i
  refine ⟨⟨P.L.P.left (B₀.levi.equiv u) M.origin, ?_⟩⟩
  have h₀ : Q.point.twist.origin ∈ twistedCoset B (twistRationalMap F D.G).range
      Q.point.twist.origin := ⟨1, Subgroup.one_mem _, B.one_left _⟩
  have hb : B.left (twistRationalMap F D.G u) Q.point.twist.origin =
      B.conj (D₀.integral.y i)⁻¹ Q.point.twist.base := he
  rw [C.coordinates.incl, M.ambient, ← hb, B₀.levi.left _ _ h₀, B₀.levi.origin,
    B₀.levi.equiv_val]

/-- The geometric realization of the subgroup is the ordinary extension of points. -/
theorem coordinate (a : P.M) : C.coordinates.f a =
    twistRationalMap F D.G (B₀.levi.equiv.symm a) := by
  have he : M.f (B₀.levi.equiv.symm a) = a := by
    apply Subtype.ext
    exact (B₀.realization.group _).symm.trans
      (congrArg Subtype.val (B₀.levi.equiv.apply_symm_apply a))
  exact (congrArg C.coordinates.f he.symm).trans (M.geometric _)

/-- The unipotent element is the one selected in the integral Jordan row. -/
abbrev unipotent (x : D₀.Classes) : rationalPoints D.G := (D₀.integral.row i x).u

theorem lift_unipotent (x : D₀.Classes) :
    P.L.incl (P.L.P.left (B₀.levi.equiv (D₀.unipotent i x)) (D₀.torsionPoint i).val) =
      D₀.family.classes.ϕ ⟨i,x⟩ := by
  rw [C.coordinates.incl, (D₀.torsionPoint i).property]
  exact (D₀.integral.ambient i x).2.factor.symm

theorem vector_eq (x : D₀.Classes) : D₀.integral.x i x = leviLieTransport (SeparableClosure F)
    (D₀.leviMap i) (lieClassPoint (SeparableClosure F) D₀.lower.group D₀.x x) := by
  unfold leviMap leviLieTransport
  rw [DiagramLeviCoverProof.targetMapLinear_comp]
  rfl

namespace Refined
variable {D₀ i} (J : D₀.Refined)

/-- Image of the base vector before exponentiation. -/
def initial (i : D₀.Twists) := leviLieTransport (SeparableClosure F) (J.schemeInclusion i)
  J.toShift.shifted.basePoint

/-- Conjugacy of all geometric vectors occurring in the integral. -/
theorem conjugate (i : D₀.Twists) (x : D₀.Classes) :
    ∃ g : StableOrbit.Transporter (GeometricLie.Points (SeparableClosure F) D₀.upper.group)
        (extend (SeparableClosure F) D₀.upper.group J.X₀),
      (extend (SeparableClosure F) D₀.upper.group
        ((J.refinement i).pr ((J.refinement i).X x))).val =
          g.val • (extend (SeparableClosure F) D₀.upper.group J.X₀).val ∧
      D₀.integral.x i x = (g.val ≫ (J.toShift.shifted.D.f ≫ (J.schemeInclusion i)).hom.hom) •
        J.initial i := by
  rw [D₀.vector_eq i x]
  exact J.projection.exists_transporter (J.schemeInclusion i) _ ((J.refinement i).reps.mem x)

end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
