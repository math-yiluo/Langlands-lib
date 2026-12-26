import Langlands.Stabilization.Geometric.LocalGermExpansion
import Langlands.Stabilization.Geometric.LocalShalikaGerm
import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation
import Langlands.Stabilization.Local.Weighted.GermConsequencesProof
import Langlands.Stabilization.Local.Weighted.GermsProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation

/-! # The weighted difference on the source orbital quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M} {U : GermCentre X}
  {P : ComparisonDomain} {Q : GermPairDomain}

/-- The common regular locus near a stable semisimple class of the Levi. -/
abbrev sourceRegularNear (L : SourceLevi X M) (D : GermCentre M) : Filter M.tests.Index :=
  regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular

/-- Cutting by a clopen neighbourhood of the parameter reduces local detection on the
common regular locus to Levi separation on the whole source. -/
theorem detects_sourceRegular (L : SourceLevi X M) (D : GermCentre M) :
    Detects M.tests (regularNear M.tests D.index {D.c}) L.L.regular := by
  classical
  rw [regularNear_singleton]
  intro f hf
  obtain ⟨W, hw, ho, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp hf)
  obtain ⟨V, hv, hcv, hvw⟩ := exists_isClopen_mem_of_isOpen ho hc
  let A := sourceTests M.d D.param.P
  have hz : A.project hv f = 0 := by
    obtain ⟨a, ha⟩ := M.tests.kernel.mkQ_surjective (A.project hv f)
    rw [← ha]
    change M.tests.classOf a = 0
    apply (LinearMap.mem_ker (f := M.tests.classOf)).mp
    rw [Tests.ker_classOf]
    refine leviSeparation X.G M.G X.α M.α L.L M.D M.d a ?_
    intro i
    change M.tests.eval i.val (M.tests.kernel.mkQ a) = 0
    rw [ha]
    refine (A.eval_project hv f i.val).trans ?_
    split
    · next hi => exact hw (hvw hi) i.val rfl i.property
    · rfl
  apply eventually_comap.mpr
  filter_upwards [hv.isOpen.mem_nhds hcv] with y hy i hi
  have he := A.eval_project hv f i
  have hi' : A.index i ∈ V := show D.index i ∈ V by rw [hi]; exact hy
  rw [hz, map_zero, ite_eq_left hi'] at he
  exact he.symm

/-- Restriction to ambient regular points does not change the subspace of null tests. -/
theorem sourceRegularNear_vanishing (L : SourceLevi X M) (D : GermCentre M) :
    vanishing M.tests (sourceRegularNear L D) =
      vanishing M.tests (regularNear M.tests D.index {D.c}) := by
  apply le_antisymm
  · exact fun f hf => detects_sourceRegular L D f (eventually_inf_principal.mp hf)
  · exact fun _ hf => Eventually.filter_mono inf_le_left hf

/-- The ordinary projection at the source centre is a germ on the common regular locus. -/
theorem isGerm_sourceRegularNear (L : SourceLevi X M) (D : GermCentre M) :
    IsGerm M.tests (sourceRegularNear L D) D.ordinary := by
  let : FiniteDimensional ℂ (LocalTests M.tests (regularNear M.tests D.index {D.c})) := D.finite
  obtain ⟨-, -, hr, hg⟩ := ordinaryShalikaLaws M.tests _ D.index {D.c} (finite_singleton D.c)
  have h := (hg.2 _ hr).1
  refine ⟨?_, fun f => (h.2 f).filter_mono inf_le_left⟩
  rw [geometricAt, sourceRegularNear_vanishing]
  exact h.1

/-- Only the outer part of the germ induction hypothesis. In particular no restriction
of the germ comparison for `t` itself occurs here. -/
def PriorSourceGerms {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    (Q : GermPairDomain) (t : LocalTriplet X) : Prop :=
  ∀ {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {Y N : SourceSpace K}
    (s : LocalTriplet Y), TripletPrior s.kind s.dimSC t.kind t.dimSC →
      ∀ A : SourceLevi Y N, GermPairAssertion Q s A

/-- A single lower term in two parallel descents of the ambient germ. The input to
the lower germ tends to its centre in the equisingular domain. The map back, including
any coefficients, is the same in the two formulas. -/
structure SourceGermDescentTerm (Q : GermPairDomain) (t : LocalTriplet X)
    (L : SourceLevi X M) (D : GermCentre M) where
  Y : SourceSpace F
  N : SourceSpace F
  s : LocalTriplet Y
  prior : TripletPrior s.kind s.dimSC t.kind t.dimSC
  A : SourceLevi Y N
  C : ComparisonInputs s A
  d : GermCentre N
  u : GermCentre Y
  contains : u.Contains A d
  hE : Dist N.tests →ₗ[ℂ] Dist Y.tests
  h : Dist N.tests →ₗ[ℂ] Dist Y.tests
  selected : Q C d u hE h
  arg : M.tests.Index → Dist N.tests
  tends : Tendsto arg (sourceRegularNear L D) (d.near (equisingularSupport A))
  lift : M.tests.Index → Dist Y.tests →ₗ[ℂ] Dist X.tests

variable {gE g : Dist M.tests →ₗ[ℂ] Dist X.tests}

/-- The two sufficient alternatives for the ambient term of (3.3), after fixing
a test. For descent use two finite expansions in the same lower rows. For a central
class compare only elliptic coefficients and require vanishing on the complement. -/
inductive SourceTopTerms (Q : GermPairDomain) (t : LocalTriplet X) (L : SourceLevi X M)
    (D : GermCentre M) (U : GermCentre X) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (f : X.tests.Q) : Prop where
  | descent {J : Type} [Fintype J] (a : J → SourceGermDescentTerm Q t L D)
      (endo : ∀ᶠ i in sourceRegularNear L D, gE (M.tests.eval i) =
        ∑ j, (a j).lift i ((a j).hE ((a j).arg i)))
      (inv : ∀ᶠ i in sourceRegularNear L D, g (M.tests.eval i) =
        ∑ j, (a j).lift i ((a j).h ((a j).arg i)))
  | central {J : Type} [Fintype J] (b : Module.Basis J ℂ (supportedOn X.tests U.index {U.c}))
      (hE : LinearMap.range gE ≤ supportedOn X.tests U.index {U.c})
      (h : LinearMap.range g ≤ supportedOn X.tests U.index {U.c}) (ell : Set J)
      (elliptic : ∀ j ∈ ell, ∀ᶠ i in sourceRegularNear L D,
        regularCoord b hE i j = regularCoord b h i j)
      (parabolic : ∀ j ∉ ell, (b j : Dist X.tests) f = 0)

theorem SourceTopTerms.cancel {f : X.tests.Q} (h : SourceTopTerms Q t L D U gE g f)
    (ig : PriorSourceGerms Q t) :
    ∀ᶠ i in sourceRegularNear L D, gE (M.tests.eval i) f = g (M.tests.eval i) f := by
  cases h with
  | descent a endo inv =>
    have he (j) := (a j).tends.eventually (ig (a j).s (a j).prior (a j).A (a j).C
      (a j).d (a j).u (a j).hE (a j).h (a j).contains (a j).selected)
    filter_upwards [endo, inv, eventually_all.mpr he] with i h₁ h₂ hi
    rw [h₁, h₂]
    exact congrArg (fun δ : Dist X.tests => δ f)
      (Finset.sum_congr rfl fun j _ => congrArg ((a j).lift i) (hi j).1)
  | central b hE h ell he hp => exact top_cancel_of_central b h hE f ell he hp

/-- The two comparisons needed for a strictly intermediate term. The lower germ uses
an earlier triplet. The upper integral uses a strictly larger Levi in `t`. -/
theorem source_intermediate_comparisons
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (a : GermPairTerm P Q t L D) :
    ∀ᶠ x in D.near (equisingularSupport L), a.gE x = a.g x ∧
      a.rows.E.integral a.rows.stable (a.g x) = a.rows.invariant.integral (a.g x) := by
  have h := ig a.triplet a.prior a.levi.lower a.lower D a.target a.gE a.g a.contains a.germs
  have he := ih.2 a.levi.upper a.larger a.rows a.selected
  filter_upwards [h.filter_mono (D.near_mono a.restrict)] with x hx
  exact ⟨hx.1, (((sourceStabilityLaws a.levi.Y X).2.2 _ _).1 _).mp he _ hx.2.1⟩

variable {H : Type} [Fintype H] {m : H → GermPairTerm P Q t L D} {C : ComparisonInputs t L}

/-- Construct the data of (3.3) from paired source expansions on the equisingular domain.
The diagonal on both sides is the ordinary Shalika projection of the Levi. -/
def weightedGermData_of_source
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L)))
    (hp : PairedGermExpansion C U m gE g) (f : X.tests.Q) (htop : SourceTopTerms Q t L D U gE g f) :
    WeightedGermData.{0,0,0,0} (isGerm_sourceRegularNear L D)
      (fun i => weightedDefect C (M.tests.eval i) f) where
  B := X.tests
  test := f
  Y := U.param.T
  p := U.index
  C := {U.c}
  near := D.near (equisingularSupport L)
  tendsto := ht
  I := C.invariant.integral
  IE := C.E.integral C.stable
  regular := EventuallyEq.rfl
  «ι» := H
  T := fun j => (m j).levi.Y.tests
  J := fun j => (m j).rows.invariant.integral
  JE := fun j => (m j).rows.E.integral (m j).rows.stable
  h := fun j => (m j).g
  hE := fun j => (m j).gE
  gE := D.ordinary
  topGerm := g
  topGermE := gE
  expansion := hp.2
  expansionE := hp.1
  levi_germ := Eventually.of_forall fun _ => rfl
  proper_germ j := (ht.eventually (source_intermediate_comparisons ih ig (m j))).mono
    fun _ h => h.1
  proper_coeff j := (ht.eventually (source_intermediate_comparisons ih ig (m j))).mono
    fun _ h => LinearMap.congr_fun h.2 f
  top_cancel := htop.cancel ig

/-- Formula (3.4) as a germ on ambient-regular rows of the source. -/
theorem weightedDefect_source_germ
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L)))
    (hp : PairedGermExpansion C U m gE g) (f : X.tests.Q) (htop : SourceTopTerms Q t L D U gE g f) :
    ∀ᶠ i in sourceRegularNear L D,
      weightedDefect C (M.tests.eval i) f = weightedDefect C (D.ordinary (M.tests.eval i)) f :=
  (weightedGermData_of_source ih ig ht hp f htop).eventuallyEq

/-- One linear choice of compact orbital representatives at `D`. The values on the whole
singular space hold for every test. Agreement with nearby regular rows holds for tests
satisfying the ambient term alternatives. -/
theorem exists_source_local_epsilon
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L) (ig : PriorSourceGerms Q t)
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L)))
    (hp : PairedGermExpansion C U m gE g) :
    ∃ e : X.tests.Q →ₗ[ℂ] M.tests.Q,
      (∀ f, ∀ τ ∈ D.distributions, τ (e f) = weightedDefect C τ f) ∧
      ∀ f, SourceTopTerms Q t L D U gE g f →
        ∀ᶠ i in sourceRegularNear L D, M.tests.eval i (e f) = weightedDefect C (M.tests.eval i) f := by
  let R := sourceRegularNear L D
  let B := geometricAt M.tests R
  have hB : D.distributions = B := by
    rw [D.distributions_eq]
    unfold B R geometricAt
    rw [sourceRegularNear_vanishing]
  let : FiniteDimensional ℂ (LocalTests M.tests R) := by
    unfold LocalTests R
    rw [sourceRegularNear_vanishing]
    exact D.finite
  let E : M.tests.Q →ₗ[ℂ] Module.Dual ℂ B := B.subtype.dualMap.comp (Module.Dual.eval ℂ M.tests.Q)
  have hs : Function.Surjective E := by
    intro δ
    obtain ⟨u, hu, -⟩ := exists_localRepresentative (isGerm_sourceRegularNear L D) δ
    exact ⟨u, LinearMap.ext hu⟩
  obtain ⟨s, h⟩ := E.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let Δ := ((weightedDefect C).comp B.subtype).dualMap.comp (Module.Dual.eval ℂ X.tests.Q)
  let e := s.comp Δ
  have hval (f) (τ) (hτ : τ ∈ D.distributions) : τ (e f) = weightedDefect C τ f :=
    LinearMap.congr_fun (LinearMap.congr_fun h (Δ f)) ⟨τ, hB.le hτ⟩
  refine ⟨e, hval, fun f htop => ?_⟩
  filter_upwards [(isGerm_sourceRegularNear L D).2 (e f),
    weightedDefect_source_germ ih ig ht hp f htop] with i hi he
  rw [← hi, he]
  exact hval f _ (D.ordinary_mem _)

#check PriorSourceGerms
#check exists_source_local_epsilon

end Langlands.Stabilization.Geometric
