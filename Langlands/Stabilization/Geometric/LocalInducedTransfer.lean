import Langlands.Stabilization.Geometric.LocalTransferSupport
import Langlands.Stabilization.Geometric.LocalIndividualGerms
import Langlands.Stabilization.Geometric.LocalInducedComparison

/-! # Stable induction, transfer, and the individual weighted difference -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- A transpose carries finite parameter support to its image when the
    original map intertwines clopen cuts along the parameter map. -/
theorem transpose_supported_image {A B : Tests.{0,0}} {X Y T U : Type}
    [TopologicalSpace T] [TopologicalSpace U] [ZeroDimensionalSpace T]
    [ZeroDimensionalSpace U] [T2Space T] [T2Space U]
    (P : ClopenTests A X T) (Q : ClopenTests B Y U) (L : A.Q →ₗ[ℂ] B.Q)
    {j : U → T} (hj : Continuous j)
    (cut : ∀ {V : Set T} (hv : IsClopen V) x, L (P.project hv x) = Q.project (hv.preimage hj) (L x))
    {S : Set U} (hs : S.Finite) {δ : Dist B} (hd : δ ∈ Q.supported S) :
    L.dualMap δ ∈ P.supported (j '' S) := by
  rw [Q.supported_eq_annihilator hs, Submodule.mem_dualAnnihilator] at hd
  rw [P.supported_eq_annihilator (hs.image j), Submodule.mem_dualAnnihilator]
  intro x hx
  obtain ⟨V, hv, hV, hz⟩ := (P.mem_away_iff (hs.image j) x).mp hx
  apply hd (L x)
  refine (Q.mem_away_iff hs _).mpr ⟨_, hv.preimage hj, image_subset_iff.mp hV, ?_⟩
  rw [← cut hv, hz, map_zero]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
  {Y V : StableSpace F} {e : LocalWeightedDatum R (WeilAt F)}

/-- Geometric support of the transfer of a stable geometric distribution,
    with rational orbit finiteness needed only at the norm parameters. -/
theorem TransferParameters.geometric {P : StableClassParameter R} {Q : StableFibres e.Y}
    (N : TransferParameters e P Q)
    (reps : ∀ c, OrbitRepresentatives R.α (P.fibre (N.norm c)))
    {δ : Dist e.Y.tests} (hd : δ ∈ stableGeom e.Y) : e.transfer.dualMap δ ∈ sourceGeom R := by
  obtain ⟨S, hs, hS⟩ := geom_has_finite_support (rationalTwist e.Y.θ) e.Y.E.project
    (stableTests e.Y.s Q.Q) Q.Q.value (fun _ => rfl) Q.invariant hd
  have hm := transpose_supported_image (sourceTests R.d P.P) (stableTests e.Y.s Q.Q)
    e.transfer N.continuous (fun {_} => N.project) hs hS
  refine supported_le_geom (rationalTwist R.α) id (sourceTests R.d P.P) P.P.value
    (fun _ => rfl) (finiteOrbits_preimage _ (hs.image N.norm) ?_) hm
  rintro _ ⟨c, _, rfl⟩
  exact P.jordan.finiteOrbits (reps c) fun s h => by simp [StableClassParameter.fibre, h]

/-- Compatibility of the stable parameters downstairs with inclusion of
    an auxiliary Levi on the common regular set. -/
structure RestrictionParameters (B : TargetLevi Y V) (P : StableFibres Y) (Q : StableFibres V) where
  incl : Q.T → P.T
  continuous : Continuous incl
  regular : ∀ i : B.W.up.regular, (stableTests Y.s P.Q).index (B.W.up.ambient i) =
    incl ((stableTests V.s Q.Q).index i.val)

variable (laws : DescentLaws.{0})

namespace RestrictionParameters
variable {B : TargetLevi Y V} {P : StableFibres Y} {Q : StableFibres V}
  (N : RestrictionParameters B P Q)

theorem project {U : Set P.T} (hu : IsClopen U) (x : Y.tests.Q) :
    B.restrict laws ((stableTests Y.s P.Q).project hu x) =
      (stableTests V.s Q.Q).project (hu.preimage N.continuous) (B.restrict laws x) := by
  classical
  apply StableRestriction.eq_of_eval B.W V.s V.coherent V.central stableSeparation
  intro i
  refine (B.eval laws i _).trans (((stableTests Y.s P.Q).eval_project hu x
    (B.W.up.ambient i)).trans ?_)
  refine Eq.trans ?_ ((stableTests V.s Q.Q).eval_project (hu.preimage N.continuous)
    (B.restrict laws x) i.val).symm
  simp only [N.regular i, mem_preimage]
  split
  · exact (B.eval laws i x).symm
  · rfl

include N in
theorem geometric {δ : Dist V.tests} (hd : δ ∈ stableGeom V) :
    (B.restrict laws).dualMap δ ∈ stableGeom Y := by
  obtain ⟨S, hs, hS⟩ := geom_has_finite_support (rationalTwist V.θ) V.E.project
    (stableTests V.s Q.Q) Q.Q.value (fun _ => rfl) Q.invariant hd
  have hm := transpose_supported_image (stableTests Y.s P.Q) (stableTests V.s Q.Q)
    (B.restrict laws) N.continuous (fun {_} => N.project laws) hs hS
  refine stable_supported_le Y P.Q (finiteOrbits_preimage _ (hs.image N.incl) ?_) hm
  exact fun c _ => P.jordan.finiteOrbits (P.reps c) fun s h => by simp [h]

end RestrictionParameters

variable {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain}
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {J : Type} [Fintype J]

/-- Induction from the auxiliary Levi gives zero for the individual
    difference. The constant term identity for transfer is tested only
    at the common regular points of the smaller auxiliary Levi. -/
theorem InducedDiagram.induced_individual (D : InducedDiagram t L R A J)
    (C : ComparisonInputs t L) (i : C.E.Idx) (e : LocalWeightedDatum R (WeilAt F))
    (B : TargetLevi (C.E.levi i).Y e.Y)
    {U : StableFibres (C.E.levi i).Y} {Q : StableFibres e.Y} {G : StableClassParameter R}
    (N : RestrictionParameters B U Q) (n : TransferParameters e G Q)
    (reps : ∀ c, OrbitRepresentatives R.α (G.fibre (n.norm c)))
    (matchReg : ∀ x (p : B.W.up.regular),
      (C.E.levi i).Y.tests.eval (B.W.up.ambient p) ((C.E.levi i).transfer x) =
        e.Y.tests.eval p.val (e.transfer (D.inner.constant laws x)))
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (c : ∀ j, ComparisonInputs (D.s j) (D.lower j)) (sel : ∀ j, D.d j ≠ 0 → P (c j))
    (δ : Dist e.Y.tests) (hd : δ ∈ stableGeom e.Y)
    (ord : C.invariant.integral ((D.inner.constant laws).dualMap (e.transfer.dualMap δ)) =
      ∑ j, (D.d j : ℂ) • ((D.upper j).constant laws).dualMap ((c j).invariant.integral (e.transfer.dualMap δ)))
    (endo : C.E.integral C.stable ((D.inner.constant laws).dualMap (e.transfer.dualMap δ)) =
      ∑ j, (D.d j : ℂ) • ((D.upper j).constant laws).dualMap
        ((c j).E.integral (c j).stable (e.transfer.dualMap δ))) :
    individualDifference C i ((B.restrict laws).dualMap δ) = 0 := by
  have eq (x : M.tests.Q) : B.restrict laws ((C.E.levi i).transfer x) =
      e.transfer (D.inner.constant laws x) := by
    apply StableRestriction.eq_of_eval B.W e.Y.s e.Y.coherent e.Y.central stableSeparation
    exact fun p => (B.eval laws p _).trans (matchReg x p)
  have et : (C.E.levi i).transfer.dualMap ((B.restrict laws).dualMap δ) =
      (D.inner.constant laws).dualMap (e.transfer.dualMap δ) :=
    LinearMap.ext fun x => congrArg δ (eq x)
  rw [individualDifference_eq C i (N.geometric laws hd), et,
    D.induced_defect laws C ih c sel _ (n.geometric reps hd) ord endo, neg_zero]

end Langlands.Stabilization.Geometric
