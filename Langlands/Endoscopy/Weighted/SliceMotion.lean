import Langlands.Endoscopy.Weighted.MatchedSlices
import Langlands.Endoscopy.Weighted.ShiftCoordinates
import Langlands.Endoscopy.Weighted.ShiftCentralizerProof
import Langlands.Endoscopy.Weighted.ClassTorus
import Langlands.Endoscopy.Weighted.IntervalDescent

/-! # Equisingular slices along an intermediate split center -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted

universe u v t e s
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] {S : Finset (I → ℤ)}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

namespace ShiftCoordinates
variable (C : ShiftCoordinates F I) {G : GroupScheme (Spec (CommRingCat.of F))}
  (i : C.T.toGrp ⟶ G)

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] in
theorem centralizer_le (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.T.toGrp) :
    torusCentralizer i ≤ Dynamic.centralizer (ν ≫ i) := by
  intro U g hg
  rw [Dynamic.mem_centralizer]
  have h := hg (U ⊗ (Gm (Spec (CommRingCat.of F))).X) (fst _ _) (snd _ _ ≫ ν.hom.hom)
  rw [Dynamic.orbit, Grp.comp_hom_hom, ← Category.assoc, ← h.eq, mul_assoc, mul_inv_cancel, mul_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] in
theorem fixed_by_point (a : rationalPoints C.T.toGrp) :
    i ≫ (G.innerIso (rationalPoints.map i a)).hom = i := by
  rw [rationalPoints.map_apply, ← innerIso_hom_comp, SplitExistence.innerIso_hom_eq_id_of_comm,
    Category.id_comp]

variable [IsAffineHom G.X.hom] {θ : G ≅ G}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The action at a translated rational point fixes the same torus, and
multiplication of parameters gives the shift without conjugating representatives. -/
theorem point_shifts (p : rationalPoints G) (h : i ≫ (adjointAt θ p).hom = i)
    (hs : ∀ χ ∈ roots i, C.coord χ ∈ S) :
    CentralTorusShifts (RingHom.id F) (torusCentralizer i)
      (fun a : rationalPoints C.T.toGrp => adjointAt θ (rationalPoints.map i a * p))
      (fun r => G.innerIso (rationalPoints.map i (C.point (RingHom.id F) r))) S
      (fun r a => C.point (RingHom.id F) r * a) := by
  refine ⟨⟨C.T, i, C.coord, C.point (RingHom.id F), C.split, rfl, hs, ?_, fun _ => rfl,
    C.characterValue (RingHom.id F)⟩, ?_⟩
  · intro a
    have he : (adjointAt θ (rationalPoints.map i a * p)).hom =
        (adjointAt θ p).hom ≫ (G.innerIso (rationalPoints.map i a)).hom := by
      rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom, Category.assoc]
    rw [he, ← Category.assoc, h, C.fixed_by_point]
  · intro a
    refine Eventually.of_forall fun r => ⟨Iso.refl G, SubgroupFunctor.comap_id _, ?_⟩
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rw [map_mul, mul_assoc,
      adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom, Category.assoc]

theorem generic [CharZero F] [LocallyOfFiniteType G.X.hom] (p : rationalPoints G)
    (h : i ≫ (adjointAt θ p).hom = i) (hs : ∀ χ ∈ roots i, C.coord χ ∈ S) :
    ∀ᶠ r in 𝓝[Unramified.positions F S] 1, Equisingular (torusCentralizer i)
      (adjointAt θ (rationalPoints.map i (C.point (RingHom.id F) r) * p)) := by
  have d := C.point_shifts i p h hs
  have he := shiftCentralizer F I F (RingHom.id F) G _
    (splitTorusCentralizer_isClosedRepresentable_overRing i C.split)
    (rationalPoints C.T.toGrp) S _ _ _ d.shiftWeights d.shiftRepresentatives 1
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with r hr hp
  simpa only [mul_one] using hr hp

end ShiftCoordinates

namespace Unramified.SliceChart
attribute [local instance] affine finite aff
variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {R : Ordinary A} {O : OrbitalSpace A p} (B : SliceChart.{u,v,t,e,s} F R O)
  (C : ShiftCoordinates F I) (i : C.T.toGrp ⟶ B.G)

/-- The cocharacter defining the slice Levi factors through the torus
of shifts. The label on each shifted point is prescribed by the induction map. -/
structure Motion (S : Finset (I → ℤ)) (label : Torus F I → Y) where
  ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.T.toGrp
  factor : B.χ = ν ≫ i
  roots_mem : ∀ χ ∈ roots i, C.coord χ ∈ S
  x : O.X
  fixed : i ≫ (adjointAt B.θ (B.points.coord x)).hom = i
  labels : ∀ᶠ r in 𝓝[positions F S] 1, ∃ y, O.π y = label r ∧
    B.points.coord y = rationalPoints.map i (C.point (RingHom.id F) r) * B.points.coord x

variable {B C i} {label : Torus F I → Y} (m : B.Motion C i S label)

include m in
theorem Motion.nonzero [CharZero F] :
    ∀ᶠ r in 𝓝[positions F S] 1, B.classes.value (label r) ≠ 0 := by
  have hle : torusCentralizer i ≤ Dynamic.centralizer B.χ := by
    rw [m.factor]
    exact C.centralizer_le i m.ν
  filter_upwards [C.generic i _ m.fixed m.roots_mem, m.labels] with r hr hy
  obtain ⟨y, he, hcoord⟩ := hy
  rw [← he, ← B.classes.equisingular, hcoord]
  exact fun L _ _ j hj => (hr L j hj).trans hle

include m in
theorem Motion.unit [CharZero F] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] :
    ∀ᶠ r in 𝓝[positions F S] 1, B.normalized.UnitData.{u,v,t,e,t,s} F (label r) ∧
      B.normalized.AtClass (label r) :=
  m.nonzero.mono fun _ hr => B.unit _ hr

end Unramified.SliceChart

namespace InvariantCut.InductionRows
open Nonstandard Characters Unramified Module GMFamily BasisRestriction LeviRootRow
open scoped RealInnerProductSpace

universe a b
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,a,b}} {σ : Γ →* D.datum.Aut}
  {V : Type e} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {E : V ≃ₗ[ℝ] RealCocharacters D}
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {base : Basis I ℤ (lattice E σ M)} {hr : IsRootSet (relativeRoots E σ Set.univ)}
  {A : Tests.{u,v}} {P : (h.rootCoordinates E base hr).Row A}
  {C : Type s} [TopologicalSpace C] [TopologicalSpace A.Index] {p : A.Index → C}
  {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  {q : ∀ R, (P.target R).Index → Y R} (N : InductionRows E base hr P p q)
  (Q : ∀ R, OrbitalSpace (P.target R) (q R))
  {K : Type} [Fintype K] {L H : h.Interval} (c : Basis K ℤ (lattice E σ L.roots))
  (label : Torus F I → C → C) (x : C)

/-- One rational motion for each term of the interval, with the same
underlying intermediate torus coordinates. -/
def SliceMotions (H : h.Interval) : Prop :=
  ∃ T : ShiftCoordinates F K, ∀ R, L ≤ R → R ≤ H →
    ∃ (B : SliceChart.{u,v,t,e,s} F (P.J R H) (Q R)) (i : T.T.toGrp ⟶ B.G),
      Nonempty (B.Motion T i (L.cut.rootCoordinates E c hr).characters
        (fun r => (N.term R).classes (label (torusMap (matrix E L base c) r) x)))

/-- The simultaneous slice condition of `Stages.IntervalTests`. -/
theorem SliceMotions.slices [CharZero F] [∀ R, T2Space (Y R)] [∀ R, LocallyCompactSpace (Y R)]
    [∀ R, TotallyDisconnectedSpace (Y R)] (m : N.SliceMotions Q c label x H) :
    ∀ᶠ r in 𝓝[positions F (L.cut.rootCoordinates E c hr).characters] 1,
      ∀ R, L ≤ R → R ≤ H → ∃ D : LeviSlices.{u,v,s,e} (P.J R H) (Q R),
        D.UnitData.{u,v,t,e,t,s} F ((N.term R).classes (label (torusMap (matrix E L base c) r) x)) := by
  obtain ⟨T, hT⟩ := m
  apply eventually_all.mpr
  intro R
  by_cases hR : L ≤ R ∧ R ≤ H
  · obtain ⟨B, i, ⟨hm⟩⟩ := hT R hR.1 hR.2
    exact hm.unit.mono fun r hr _ _ => ⟨B.normalized, hr.1⟩
  · exact Eventually.of_forall fun _ h₁ h₂ => (hR ⟨h₁, h₂⟩).elim

end InvariantCut.InductionRows
end Langlands.Endoscopy.Weighted
