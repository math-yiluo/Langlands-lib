import Langlands.Stabilization.Local.TwistedMeasuredDescent
import Langlands.Stabilization.Local.TwistedMeasuredRowsProof
import Langlands.Stabilization.Local.TwistedParametersProof
import Langlands.Stabilization.Local.TwistedLiftProof
import Langlands.Stabilization.Local.EndoscopicLinkProof
import Langlands.Stabilization.Local.CompactWeightedProof

/-! # Descent through the Levi transfer by the individual links -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : LeviTransfers L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {T : Type z} [TopologicalSpace T]
  {B : MeasuredLevi.{w} E} {Q : TransferLabels E T} {D : Set T}
  {G : N → SourceSpace F}

theorem MeasuredLink.compact_apply (H : MeasuredLink B Q D G) (δ : Dist M.tests)
    (f : X.tests.Q) : H.compact δ f = ∑ l, H.IE l δ (H.θ l f) := by
  simp only [MeasuredLink.compact, LinearMap.sum_apply, LinearMap.flip_apply,
    LinearMap.comp_apply]

private theorem weighted_terms (R : E.rows) (d : E.inputs) :
    E.weighted R d = ∑ i, (E.ambient i).individual (R i) (d i).val :=
  weightedFamilySum_apply (fun i => (E.levi i).entry)
    (fun i => stableGeom (E.levi i).Y) (G := X.tests)
    (fun i => (E.ambient i).individual (R i)) d

private theorem link_on_tuple (H : MeasuredLink B Q D G) {R : E.rows} (h : B.Evaluates R)
    (d : E.inputs) (hd : Q.Carries D d) : E.weighted R d = H.compact (E.transfer d) := by
  have ht : E.transfer d = ∑ i, (E.levi i).entry.transfer.dualMap (d i).val :=
    weightedFamilySum_apply (fun i => (E.levi i).entry)
      (fun i => stableGeom (E.levi i).Y) (G := M.tests)
      (fun i => (E.levi i).entry.transfer.dualMap) d
  rw [weighted_terms, ht, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply LinearMap.ext
  intro f
  rw [H.compact_apply]
  rcases H.single i (R i) (h i) (d i) (hd i) f with hA | ⟨U, hu, hs⟩
  · obtain ⟨A⟩ := hA
    exact A.link CompactSystem.link
  · exact (DFunLike.congr_fun hu f).trans hs.link

private theorem global_descent {P : OrbitParameter M.α T} (A : LeviParameters E P)
    (H : MeasuredLink B A.target Set.univ G)
    {R : E.rows} (h : B.Evaluates R) :
    E.Descends R ∧ ∀ δ ∈ sourceGeom M, E.integral R δ = H.compact δ := by
  have hl (d : E.inputs) : E.weighted R d = H.compact (E.transfer d) := by
    apply link_on_tuple H h d
    intro i
    obtain ⟨W, hw, hd⟩ := geom_has_finite_support
      (rationalTwist (E.levi i).Y.θ) (E.levi i).Y.E.project
      (stableTests (E.levi i).Y.s (A.target i)) (A.target i).value
      (fun _ => rfl) (A.invariant i) (d i).property
    exact ⟨W, hw, Set.subset_univ _, hd⟩
  have hk : E.Descends R := by
    intro d hd
    rw [LinearMap.mem_ker, hl, LinearMap.mem_ker.mp hd, map_zero]
  refine ⟨hk, fun δ hδ => ?_⟩
  have hr : LinearMap.range E.transfer = sourceGeom M := E.image
  obtain ⟨d, rfl⟩ := hr.ge hδ
  exact (endoscopicIntegral_transfer (fun i => (E.levi i).entry)
    (fun i => stableGeom (E.levi i).Y) (fun i => (E.ambient i).individual (R i)) hk d).trans (hl d)

set_option maxHeartbeats 1800000 in
theorem twistedMeasuredDescent : TwistedMeasuredDescentStatement.{w,z} := by
  intro F _ _ _ _ _ X M L E N _ _ _ _ G T _ _ _ P Q hm B D H
  obtain ⟨A, hA⟩ := (twistedParameters E P Q hm).1
  subst Q
  choose R hr hu _ _ hs using fun i => twistedMeasuredRows (E.ambient i) (B i)
  have hl := link_on_tuple H (R := R) hr
  refine ⟨R, hr, fun R' h' => funext fun i => hu i _ (h' i), hl, ?_, ?_, ?_⟩
  · intro d d' hd hd' he
    rw [hl d hd, hl d' hd', he]
  · intro he
    subst D
    exact global_descent A H hr
  intro f
  choose Ω hΩ hv using fun i => hs i f
  let K := ⋃ i, (A.target i).value '' Ω i
  refine ⟨K, isCompact_iUnion (fun i => (hΩ i).image (A.target i).continuous), ?_⟩
  have van (W : Set T) (hw : W ⊆ D) (hfin : W.Finite) (hk : Disjoint W K) (d : E.inputs)
      (hd : ∀ i, StableSupport (E.levi i).Y (d i) ((A.target i).value ⁻¹' W)) :
      H.compact (E.transfer d) f = 0 := by
    have hD : TransferLabels.Carries (E := E) A.target D d := fun i =>
      ⟨W, hfin, hw, hd i⟩
    rw [← hl d hD, weighted_terms, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => hv i _ _ (hd i) (Set.disjoint_left.mpr ?_)
    rintro x hx ⟨g, a, ha, rfl⟩
    exact Set.disjoint_left.mp hk hx
      (Set.mem_iUnion.mpr ⟨i, a, ha, (A.invariant i (MulOpposite.unop g) a).symm⟩)
  constructor
  · intro W hw hfin hk δ hδ hsupp
    obtain ⟨d, rfl, hd⟩ := (twistedLift E P A).1 W hfin δ hδ hsupp
    exact van W hw hfin hk d hd
  · intro p hp hn
    obtain ⟨d, he, hd⟩ := (twistedLift E P A).2 p
    rw [← he]
    exact van _ (Set.singleton_subset_iff.mpr hp) (Set.finite_singleton _)
      (Set.disjoint_singleton_left.mpr hn) d hd

end Langlands.Stabilization.Local.Twisted
