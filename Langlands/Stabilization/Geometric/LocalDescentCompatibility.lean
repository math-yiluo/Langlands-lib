import Langlands.Stabilization.Geometric.LocalEllipticTop
import Langlands.Stabilization.Geometric.LocalIndividualEpsilon
import Langlands.Stabilization.Geometric.LocalSourceDescent
import Langlands.Stabilization.Local.Weighted.EndoscopicInductionProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent
import Langlands.Endoscopy.SimultaneousTransfer.TowerSeparation

/-! # Common descent data for the elliptic and cuspidality arguments -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} (laws : DescentLaws.{0})

theorem constant_eq_normalized {A : SourceLevi M R} {c : M.tests.Q →ₗ[ℂ] R.tests.Q}
    (h : Twisted.NormalizedTerm A c) : A.constant laws = c := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  obtain ⟨g, hg, he⟩ := A.onTests laws f
  obtain ⟨g', he', hg'⟩ := h f
  have eq : g = g' := by
    ext x
    exact (hg x).trans (hg' x).symm
  exact he.trans ((congrArg R.tests.classOf eq).trans he')

namespace ComparisonDescent

variable {C : ComparisonInputs t L} {P : ComparisonDomain}
  {U : SourceLevi M R} {K : SourceLevi X R} {E : LeviTransfers K}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Λ : Type} [Fintype Λ] (T : Twisted.InducedRows C P U K E V Λ)

include T in
theorem selected (j : Λ) (hj : descentD T.aG T.aR T.aM (T.aL j) ≠ 0) : P (T.row j) := by
  refine T.domain j fun h => T.strict.ne ?_
  have he := ((descentD_ne_zero_iff T.gm T.strict.le (T.gl j) (T.lr j)).mp hj).2
  rwa [h, sup_eq_left.mpr T.gm] at he

def diagram : InducedDiagram t L R V Λ where
  inner := U
  Y := T.Y
  upper := T.upper
  lower := T.lower
  s := T.s
  aG := T.aG
  aM := T.aM
  aR := T.aR
  aL := T.aL
  gm := T.gm
  strict := T.strict
  gl := T.gl
  lr := T.lr
  prior j h := T.prior j h.ne'

theorem invariant (τ : Dist R.tests) (hτ : τ ∈ sourceGeom R) :
    C.invariant.integral ((U.constant laws).dualMap τ) =
      ∑ j, ((diagram T).d j : ℂ) • ((T.upper j).constant laws).dualMap
        ((T.row j).invariant.integral τ) := by
  rw [constant_eq_normalized laws T.normalized, T.ordinary τ hτ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [constant_eq_normalized laws (T.constant j)]
  rfl

theorem component (i : E.Idx) (δ : stableGeom (E.levi i).Y) :
    C.E.integral C.stable ((U.constant laws).dualMap ((E.levi i).transfer.dualMap δ.val)) =
      ∑ j, ((diagram T).d j : ℂ) • ((T.upper j).constant laws).dualMap
        ((T.row j).E.integral (T.row j).stable ((E.levi i).transfer.dualMap δ.val)) := by
  have eq : (U.constant laws).dualMap ((E.levi i).transfer.dualMap δ.val) =
      (C.E.levi (T.j i)).transfer.dualMap ((T.c' i).dualMap δ.val) := by
    rw [constant_eq_normalized laws T.normalized]
    exact LinearMap.ext fun x => congrArg δ.val (T.transfer i x)
  have he := individualDifference_eq C (T.j i) (T.allowed i δ.val δ.property)
  rw [individualDifference, weightedDefect, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, neg_sub] at he
  rw [eq, ← sub_right_inj.mp he, T.individual i δ.val δ.property]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [constant_eq_normalized laws (T.constant j)]
  rfl

theorem endoscopic (τ : Dist R.tests) (hτ : τ ∈ sourceGeom R) :
    C.E.integral C.stable ((U.constant laws).dualMap τ) =
      ∑ j, ((diagram T).d j : ℂ) • ((T.upper j).constant laws).dualMap
        ((T.row j).E.integral (T.row j).stable τ) := by
  have hm : τ ∈ LinearMap.range E.transfer := by
    rw [show LinearMap.range E.transfer = sourceGeom R from E.image]
    exact hτ
  obtain ⟨d,rfl⟩ := hm
  have ht : E.transfer d = ∑ i, (E.levi i).transfer.dualMap (d i).val :=
    weightedFamilySum_apply (fun i => (E.levi i).entry) (fun i => stableGeom (E.levi i).Y)
      (fun i => (E.levi i).transfer.dualMap) d
  rw [ht, map_sum, map_sum]
  refine (Finset.sum_congr rfl fun i _ => component laws T i (d i)).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [map_sum, map_sum, Finset.smul_sum]

def ordinary : OrdinaryDescent laws P C where
  R := R
  A := V
  J := Λ
  D := diagram T
  lower := T.row
  selected := selected T
  ord p := invariant laws T _ ((sourceStabilityLaws R M).1 U |>.1
    (((sourceStabilityLaws R M).1 U).2 p))
  endo p := endoscopic laws T _ ((sourceStabilityLaws R M).1 U |>.1
    (((sourceStabilityLaws R M).1 U).2 p))

def auxiliary (i : E.Idx) (B : TargetLevi (C.E.levi (T.j i)).Y (E.levi i).Y)
    {A : StableFibres (C.E.levi (T.j i)).Y} {Q : StableFibres (E.levi i).Y}
    {G : StableClassParameter R} (N : RestrictionParameters B A Q)
    (n : TransferParameters (E.levi i) G Q)
    (reps : ∀ c, OrbitRepresentatives R.α (G.fibre (n.norm c)))
    (matchReg : ∀ x (p : B.W.up.regular),
      (E.levi i).Y.tests.eval p.val (T.c' i x) =
        (C.E.levi (T.j i)).Y.tests.eval (B.W.up.ambient p) x) :
    IndividualDescent laws P C (T.j i) A where
  R := R
  e := E.levi i
  levi := B
  Q := Q
  G := G
  N := N
  n := n
  reps := reps
  W := V
  J := Λ
  D := diagram T
  matchReg x p := by
    rw [← matchReg]
    exact congrArg ((E.levi i).Y.tests.eval p.val)
      ((T.transfer i x).symm.trans
        (congrArg (fun c : M.tests.Q →ₗ[ℂ] R.tests.Q => (E.levi i).transfer (c x))
          (constant_eq_normalized laws T.normalized).symm))
  lower := T.row
  selected := selected T
  ord _ hδ := invariant laws T _ (n.geometric reps hδ)
  endo δ hδ := component laws T i ⟨δ,hδ⟩

theorem exists_ordinary (h : HasInducedComparisonRows C P U) :
    ∃ d : OrdinaryDescent laws P C, (⟨d.R, d.levi⟩ : Σ Y, SourceLevi M Y) = ⟨R, U⟩ := by
  obtain ⟨K, E, V, n, i, f, Λ, m, ⟨T⟩⟩ := h
  exact ⟨ordinary laws T, rfl⟩

end ComparisonDescent

namespace PrincipalDescent

attribute [local instance] PrincipalDescent.norm PrincipalDescent.inner

variable {laws : DescentLaws.{0}} {Q : StabilityDomain} {S : StableInputs t L}
  {B : LocalSystemB X} (d : PrincipalDescent laws Q S B)

/-- Restrict the induction identity to a regular point, using compatible
embeddings of the smallest Levi in the ambient group. -/
def regular (chain : ∀ j x, (d.D.upper j).L.chart.j ((d.D.lower j).L.chart.j x) =
      L.L.chart.j (d.levi.L.chart.j x))
    (proper : ∀ j, d.D.aL j ≠ d.D.aG → (d.D.upper j).L.IsProper)
    (p : d.levi.L.regular) (hreg : d.levi.L.ambient p ∈ L.L.regular) :
    StableRegularDescent S B laws d.levi p := by
  letI := d.finite
  letI := d.group
  letI := d.finiteJ
  refine {
    V := d.A
    aG := d.D.aG
    aM := d.D.aM
    aR := d.D.aR
    gm := d.D.gm
    strict := d.D.strict
    Z := d.W
    ZG := d.ZG
    ZM := d.ZM
    Λ := d.J
    aL := d.D.aL
    gl := d.D.gl
    lr := d.D.lr
    ZL := d.ZL
    Y := d.D.Y
    upper := d.D.upper
    lower := d.D.lower
    chain := chain
    proper := proper
    regular := ?_
    triplet := d.D.s
    rows := d.lower
    system := d.b
    descent := ?_ }
  · intro j
    have ha : Nonempty (RegularModel X.α
        ((d.D.upper j).L.chart.j ((d.D.lower j).L.chart.j p.val.val))) := by
      rw [chain]
      exact hreg
    exact (d.D.upper j).L.regular_of_ambient _
      (leviSemisimpleDescent _ _ _ _ (d.D.upper j).L _ ha) ha
  · rw [← stable_induction d.levi laws S.levi d.T p, d.desc p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [stable_row_independent d.T (d.lower j).levi]

end PrincipalDescent

end Langlands.Stabilization.Geometric
