import Langlands.Stabilization.Local.WeightedPadic.PrimitiveIntermediate
import Langlands.Representation.Exponents.LeviInductionEmbeddings
import Langlands.Representation.Exponents.ActualUnitaryPieceInducingTempered

/-! # Bounds for individual unitary pieces along an intermediate Levi -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Intermediate
variable {X Y : SourceSpace F} {P : ParabolicDatum X.G} {L : SourceLevi X Y}
  {z : rationalPoints X.G}

/-- The intersection data for restriction to the measured Levi. -/
abbrev Intersection (P : ParabolicDatum X.G) (L : SourceLevi X Y) (z : rationalPoints X.G) :=
  GeometricLemmaIntersectionDatum P.p P.l P.r P.hp P.hr P.hl P.hmul L.L.incl L.L.levi
    L.L.radical L.L.parabolic L.L.unipotent L.L.rational L.L.decomposition z

variable (D : Intersection P L z)
  {C : CommGroupScheme (Spec (CommRingCat.of F))} {a : C.toGrp ⟶ D.M'} (ha : IsSplitComponent a)
  (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))

private theorem induce_embedding (Q : ParabolicDatum Y.G)
    (A B : SmoothRep.{0,0,u} ℂ (rationalPoints Q.M))
    (f : A.representation.IntertwiningMap B.representation) (hf : Function.Injective f) :
    ∃ j : ((induction Y Q).obj A).representation.IntertwiningMap ((induction Y Q).obj B).representation,
      Function.Injective j :=
  ⟨leviInductionMap Q.p Q.l Q.r Q.hp Q.hl Q.hr Q.hmul (A := A) (B := B) f,
    leviInductionMap_injective Q.p Q.l Q.r Q.hp Q.hl Q.hr Q.hmul (A := A) (B := B) f hf⟩

section LeftFull
variable [IsIso D.p']

/-- The second intersection parabolic, with Levi identified by the full first intersection. -/
def ofIntersection : Intermediate P L :=
  ⟨⟨D.Q',D.L',D.U',D.q',D.lQ',D.rQ',D.hq',D.hlQ',D.hrQ',D.hmulQ'⟩,
    D.φ ≪≫ D.hl'.isoOfIsIsoParabolic (p := D.p') P.hl.isConnectedReductive⟩

theorem ofIntersection_over : (ofIntersection D).OverPoint z := by
  simpa only [OverPoint,ofIntersection,Iso.trans_hom,IsRationalLeviSubgroup.isoOfIsIsoParabolic_hom,
    Category.assoc] using D.φ_comp

private def inside : SmoothRep.{0,0,u} ℂ (rationalPoints (ofIntersection D).S.M) :=
  letI := leviPointTopology D.l' D.hl'
  letI := leviPointTopology D.lQ' D.hlQ'
  (SmoothRep.pullbackFunctor D.e).obj
    (leviUnitaryJacquetModule D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' ha σ)

private theorem piece_eq : D.unitaryPieceRep ha σ = SmoothRep.toRep.obj
    ((induction Y (ofIntersection D).S).obj (inside D ha σ)) := by
  have := P.hl.isConnectedReductive.isAffineHom
  have := L.L.rational.isConnectedReductive.isAffineHom
  let := leviPointTopology P.l P.hl
  let := leviPointTopology L.L.levi L.L.rational
  have := leviPoints_locallyCompactSpace P.p P.l P.hp P.hl
  have := leviPoints_nonarchimedeanGroup P.p P.l P.hp P.hl
  have := leviPoints_locallyCompactSpace L.L.incl L.L.levi L.L.parabolic L.L.rational
  have := leviPoints_nonarchimedeanGroup L.L.incl L.L.levi L.L.parabolic L.L.rational
  let := leviPointTopology D.l' D.hl'
  let := leviPointTopology D.lQ' D.hlQ'
  let J := (SmoothRep.pullbackFunctor D.e).obj
    (leviUnitaryJacquetModule D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' ha σ)
  let I := leviInductionFunctor.{0,u} D.q' D.lQ' D.rQ' D.hq' D.hrQ' D.hlQ' D.hmulQ'
  exact congrArg (fun A => SmoothRep.toRep.obj (I.obj A)) (show J = inside D ha σ from rfl)

set_option maxHeartbeats 1200000 in
private theorem inside_embedding :
    ∃ f : (inside D ha σ).representation.IntertwiningMap ((ofIntersection D).coeff σ).representation,
      Function.Injective f := by
  have := D.hl'.isConnectedReductive.isAffineHom
  have := D.hlQ'.isConnectedReductive.isAffineHom
  let := leviPointTopology D.l' D.hl'
  let := leviPointTopology D.lQ' D.hlQ'
  let J := leviUnitaryJacquetModule D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul' ha σ
  let i := fullParabolicUnitaryJacquetEmbedding D.p' D.l' D.r' D.hp' D.hl' D.hr' D.hmul'
    ha P.hl.isConnectedReductive σ
  let f : (SmoothRep.pullback D.e J).representation.IntertwiningMap
      ((ofIntersection D).coeff σ).representation :=
    { toLinearMap := i.val.toLinearMap
      isIntertwining' := fun m => by
        apply LinearMap.ext
        intro x
        change i.val (J.representation (D.e m) x) =
          σ.representation (rationalPoints.map (D.φ.hom ≫ D.l' ≫ D.p') m) (i.val x)
        rw [pointMap_comp_apply,← D.e_apply]
        exact LinearMap.congr_fun (i.val.isIntertwining' (D.e m)) x }
  exact ⟨f,i.property⟩

/-- Only the first intersection needs to be full. The unitary part embeds into the
original coefficient along the full Levi identification, and induction preserves this map. -/
theorem piece_embedding :
    ∃ j : (D.unitaryPieceRep ha σ).ρ.IntertwiningMap ((ofIntersection D).rep σ).representation,
      Function.Injective j := by
  rw [piece_eq]
  obtain ⟨f,hf⟩ := inside_embedding D ha σ
  exact induce_embedding (ofIntersection D).S (inside D ha σ) ((ofIntersection D).coeff σ) f hf

end LeftFull

private theorem length_bound {H : Type} [Group H] {V W U : Type u}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ H V} {ρ : Representation ℂ H W} {τ : Representation ℂ H U}
    (hs : Representation.IsSemisimpleRepresentation ρ) (e : τ.Equiv ρ)
    (j : π.IntertwiningMap ρ) (hj : Function.Injective j) :
    HomSpace.length π τ ≤ HomSpace.length τ τ := by
  let r := semisimpleIntertwiningRetraction hs j hj
  rw [HomSpace.length_congr_left τ e]
  exact Module.length_le_of_injective (HomSpace.comap τ r.map)
    (HomSpace.comap_injective τ r.map r.left_inverse.surjective)

/-- Any piece contributing to the Hom space has representative in the measured
Levi and contributes at most the length of its intermediate endomorphism space. -/
theorem piece_bound (A : Intermediate P L) (hs : Discrete σ) (hL : Confines X P σ L)
    (hA : A.OverPoint 1)
    (f : (D.unitaryPieceRep ha σ).ρ.IntertwiningMap (A.rep σ).representation) (hf : f ≠ 0) :
    z ∈ pointImage (L.L.levi ≫ L.L.incl) ∧
    HomSpace.length (D.unitaryPieceRep ha σ).ρ (A.rep σ).representation ≤
      HomSpace.length (A.rep σ).representation (A.rep σ).representation := by
  let : MeasurableSpace (rationalPoints P.M ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints P.M ⧸ Subgroup.center _) := ⟨rfl⟩
  let F₀ : D.NonzeroUnitaryPieceMap ha σ (A.rep σ) := ⟨f,hf⟩
  have : IsIso D.p' :=
    GeometricLemmaIntersectionDatum.NonzeroUnitaryPieceMap.isIso_left_of_squareIntegrable_of_necessity
      (D := D) (ha' := ha) (σ := σ) (τ := A.rep σ) (F := F₀)
      (haarM := Measure.haar) (hσsquare := hs.2 Measure.haar)
  obtain ⟨j,hj⟩ := piece_embedding D ha σ
  have hss := ((ofIntersection D).properties σ hs).semisimple
  let u := nonzeroSemisimpleIntertwiningExtension hss j hj f hf
  obtain ⟨hz,⟨E⟩⟩ := A.compare (ofIntersection D) σ hs hL hA (ofIntersection_over D)
    u.val u.property.1
  exact ⟨hz,length_bound hss (SmoothRep.equivOfIso E) j hj⟩

end Intermediate
end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
