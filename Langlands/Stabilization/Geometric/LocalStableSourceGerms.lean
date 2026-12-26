import Langlands.Stabilization.Geometric.LocalStableRows
import Langlands.Stabilization.Geometric.LocalPriorGerms
import Langlands.Stabilization.Geometric.LocalStableGermExpansion

/-! # Principal stable cancellation on source spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M} {U : GermCentre X}
  {P : StabilityDomain} {Q : StableGermDomain} {S : StableInputs t L}
  {g : Dist M.tests →ₗ[ℂ] Dist X.tests}

/-- One summand of a descent to strictly smaller stable germ problems. The lift
preserves stability on the space over the lower centre. -/
structure StableSourceDescent (Q : StableGermDomain) (S : StableInputs t L)
    (D : GermCentre M) where
  Y : SourceSpace F
  N : SourceSpace F
  s : LocalTriplet Y
  prior : TripletPrior s.kind s.dimSC t.kind t.dimSC
  A : SourceLevi Y N
  rows : StableInputs s A
  system : LocalSystemB Y
  d : GermCentre N
  u : GermCentre Y
  contains : u.Contains A d
  h : Dist N.tests →ₗ[ℂ] Dist Y.tests
  selected : Q rows system d u h
  arg : M.tests.Index → Dist N.tests
  tends : Tendsto arg (sourceRegularNear L D) (d.near (stableEquisingularSupport A rows.levi))
  lift : M.tests.Index → Dist Y.tests →ₗ[ℂ] Dist X.tests
  stable : ∀ i, ∀ δ ∈ stableSourceOver Y rows.ambient (u.param.fibre u.c),
    lift i δ ∈ stableDual X.tests (sourceRows X S.ambient)

/-- Alternative hypotheses for the ambient term in (3.5) for the principal
datum. In the central case only the nonstable elliptic coordinates are constrained
in the germ, and only the complementary parabolic values in the test. -/
inductive StableSourceTopTerms (Q : StableGermDomain) (S : StableInputs t L)
    (D : GermCentre M) (U : GermCentre X) (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (f : X.tests.Q) : Prop where
  | descent {J : Type} [Fintype J] (a : J → StableSourceDescent Q S D)
      (expansion : ∀ᶠ i in sourceRegularNear L D, g (sourceStableRow S.levi i).val =
        ∑ j, (a j).lift i ((a j).h ((a j).arg i)))
  | central {J : Type} [Fintype J] (b : Module.Basis J ℂ U.distributions)
      (h : ∀ x, g x ∈ U.distributions) (ell : Set J)
      (elliptic : ∀ j ∈ ell, (b j : Dist X.tests) ∉ stableDual X.tests (sourceRows X S.ambient) →
        ∀ᶠ i in sourceRegularNear L D,
          b.repr ⟨g (sourceStableRow S.levi i).val, h _⟩ j = 0)
      (parabolic : ∀ j ∉ ell, (b j : Dist X.tests) f = 0)

theorem StableSourceTopTerms.vanish {f : X.tests.Q} (a : StableSourceTopTerms Q S D U g f)
    (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient))
    (ig : OnPriorTriplets (StableGermAssertion Q) t.kind t.dimSC) :
    ∀ᶠ i in sourceRegularNear L D, g (sourceStableRow S.levi i).val f = 0 := by
  cases a with
  | descent a he =>
    have hs (j) := (a j).tends.eventually (ig (a j).s (a j).prior (a j).A (a j).rows
      (a j).system (a j).d (a j).u (a j).h (a j).contains (a j).selected)
    filter_upwards [he, eventually_all.mpr hs] with i hi h
    rw [hi, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ =>
      apply_eq_zero_of_mem_stableDual ((a j).stable i _ (h j)) hf
  | @central J _ b h ell he hp =>
    let v (i : M.tests.Index) : U.distributions := ⟨g (sourceStableRow S.levi i).val, h _⟩
    have hz (j : J) : ∀ᶠ i in sourceRegularNear L D, b.repr (v i) j * (b j : Dist X.tests) f = 0 := by
      by_cases hj : j ∈ ell
      · by_cases hs : (b j : Dist X.tests) ∈ stableDual X.tests (sourceRows X S.ambient)
        · exact Eventually.of_forall fun _ => by rw [apply_eq_zero_of_mem_stableDual hs hf, mul_zero]
        · exact (he j hj hs).mono fun i hi => by rw [show b.repr (v i) j = 0 from hi, zero_mul]
      · exact Eventually.of_forall fun _ => by rw [hp j hj, mul_zero]
    filter_upwards [eventually_all.mpr hz] with i hi
    change (v i : Dist X.tests) f = 0
    conv_lhs => rw [← b.sum_repr (v i)]
    rw [Submodule.coe_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul]
    exact hi j

/-- In (3.6), stability of the intermediate output uses a strict prior germ
and integral stability for a strictly larger Levi. -/
theorem stable_source_intermediate
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (ig : OnPriorTriplets (StableGermAssertion Q) t.kind t.dimSC)
    (B : LocalSystemB X) (m : StableGermTerm P Q S D) :
    ∀ᶠ x in D.near (stableEquisingularSupport L S.levi),
      m.rows.integral B (m.g x) ∈ stableDual X.tests (sourceRows X S.ambient) := by
  have hg := ig m.triplet m.prior m.levi.lower m.lower m.system D m.target m.g m.contains m.germ
  have hs := ih.2 m.levi.upper m.larger m.rows m.selected B
  filter_upwards [hg.filter_mono (D.near_mono m.restrict)] with x hx
  rw [← m.ambient]
  apply (((sourceStabilityLaws m.levi.Y X).2.2 _ _).2 _).mp hs
  exact ⟨hx.1.1, m.compatible ▸ hx.2⟩

/-- The principal stable development at a source centre, with strict
intermediate terms indexed by `H`. -/
def PrincipalExpansion (S : StableInputs t L) (B : LocalSystemB X)
    (D : GermCentre M) (U : GermCentre X) {H : Type} [Fintype H]
    (m : H → StableGermTerm P Q S D) (g : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  D.Expansion U (stableEquisingularSupport L S.levi) (S.integral B)
    (∑ j, ((m j).rows.integral B).comp (m j).g) g

variable {B : LocalSystemB X} {H : Type} [Fintype H] {m : H → StableGermTerm P Q S D}

/-- Reduction to the stable Shalika term. The germ induction needed in the
proof follows from the strictly earlier stable developments and integral results. -/
theorem PrincipalExpansion.regular
    (a : PrincipalExpansion S B D U m g)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L)))
    {f : X.tests.Q} (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient))
    (top : StableSourceTopTerms Q S D U g f) :
    ∀ᶠ i in sourceRegularNear L D,
      S.integral B (sourceStableRow S.levi i).val f =
        S.integral B (D.ordinary (sourceStableRow S.levi i).val) f := by
  have ig : OnPriorTriplets (StableGermAssertion Q) t.kind t.dimSC :=
    prior_stable_germs_of_stability (P := P) (Q := Q) ih.1 dev
  have hs := tendsto_sourceStableRow S.levi ht
  have hm := eventually_all.mpr fun j : H => stable_source_intermediate ih ig B (m j)
  filter_upwards [hs.eventually (a.2 f), hs.eventually hm, top.vanish hf ig] with i he hj hu
  rw [he, hu, zero_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
  exact fun j _ => apply_eq_zero_of_mem_stableDual (hj j) hf

/-- Linear choice of a stable test representing the principal stable integral
at all stable distributions over the centre. On the unstable tests satisfying
the ambient alternatives it also represents the nearby regular integral. -/
theorem PrincipalExpansion.exists_local_epsilon
    (a : PrincipalExpansion S B D U m g)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L))) :
    ∃ e : X.tests.Q →ₗ[ℂ] sourceStableTests S.levi,
      (∀ f, ∀ δ : stableDual M.tests (sourceRows M S.levi), δ.val ∈ D.distributions →
        sourceStableValue S.levi δ (e f) = S.integral B δ.val f) ∧
      ∀ f ∈ stableKernel X.tests (sourceRows X S.ambient), StableSourceTopTerms Q S D U g f →
        ∀ᶠ i in sourceRegularNear L D,
          sourceStableValue S.levi (sourceStableRow S.levi i) (e f) =
            S.integral B (sourceStableRow S.levi i).val f := by
  obtain ⟨e, he, hr⟩ := exists_source_stable_interpolant S.levi ht (S.integral B)
  refine ⟨e, he, fun f hf top => ?_⟩
  filter_upwards [hr f, a.regular ih dev ht hf top] with i hi hi'
  exact hi.trans hi'.symm

/-- A test obtained by gluing the regular values has the prescribed singular
values, independently of the local linear choice. -/
theorem PrincipalExpansion.singular
    (a : PrincipalExpansion S B D U m g)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L)))
    {f : X.tests.Q} (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient))
    (top : StableSourceTopTerms Q S D U g f) (u : sourceStableTests S.levi)
    (hu : ∀ᶠ i in sourceRegularNear L D,
      sourceStableValue S.levi (sourceStableRow S.levi i) u =
        S.integral B (sourceStableRow S.levi i).val f)
    (δ : stableDual M.tests (sourceRows M S.levi)) (hδ : δ.val ∈ D.distributions) :
    sourceStableValue S.levi δ u = S.integral B δ.val f := by
  obtain ⟨e, he, hr⟩ := a.exists_local_epsilon ih dev ht
  rw [← he f δ hδ]
  apply (sourceStableValue_ext S.levi ht u (e f)).mp _ δ hδ
  filter_upwards [hu, hr f hf top] with i hi hi'
  exact hi.trans hi'.symm

#check PrincipalExpansion

end Langlands.Stabilization.Geometric
