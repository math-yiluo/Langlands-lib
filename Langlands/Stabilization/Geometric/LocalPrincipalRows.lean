import Langlands.Stabilization.Geometric.LocalPrincipalFormula
import Langlands.Stabilization.Geometric.LocalEllipticTop
import Langlands.Stabilization.Ordinary.Local.RegularEquisingular

/-! # Principal stable rows on the original parabolic null space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {Z J : Type} {t : LocalTriplet X} {L : SourceLevi X M}
  {T : TranslatedUnipotent X Z J} {S : StableInputs t L} {B : LocalSystemB X}
  {P : StabilityDomain} {Q : StableGermDomain} {D : GermCentre M}

/-- The top output near a centre is stable modulo distributions
annihilating the translated parabolic null space. -/
structure PrincipalGermRows (T : TranslatedUnipotent X Z J) (S : StableInputs t L)
    (B : LocalSystemB X) (P : StabilityDomain) (Q : StableGermDomain) (D : GermCentre M) where
  U : GermCentre X
  N : Type
  [finite : Fintype N]
  m : N → StableGermTerm P Q S D
  g : Dist M.tests →ₗ[ℂ] Dist X.tests
  expansion : PrincipalExpansion S B D U m g
  top : ∀ᶠ i in sourceRegularNear L D, g (sourceStableRow S.levi i).val ∈
    stableDual X.tests (sourceRows X S.ambient) ⊔ (T.zeroSpace LinearMap.id).dualAnnihilator

namespace PrincipalGermRows

variable {U : GermCentre X} {N : Type} [Fintype N] {m : N → StableGermTerm P Q S D}
  {g : Dist M.tests →ₗ[ℂ] Dist X.tests}

/-- In particular this applies to the stable germ values supplied by
noncentral support on a generating centralizer slice. -/
def of_stable (T : TranslatedUnipotent X Z J) (exp : PrincipalExpansion S B D U m g)
    (regular : RegularEquisingularStatement) (supp : StableGermValues S D U g) :
    PrincipalGermRows T S B P Q D := by
  refine ⟨U, N, m, g, exp, ?_⟩
  have ht := tendsto_sourceStableRow S.levi ((regular F X M L).2 D)
  filter_upwards [ht.eventually supp] with i hi
  exact Submodule.mem_sup_left hi.2

def of_descent (T : TranslatedUnipotent X Z J) (exp : PrincipalExpansion S B D U m g)
    (ih : OnPriorTriplets (StabilityAssertion P) t.kind t.dimSC)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    {I : Type} [Fintype I] (a : I → StableSourceDescent Q S D)
    (eq : ∀ᶠ i in sourceRegularNear L D, g (sourceStableRow S.levi i).val =
      ∑ j, (a j).lift i ((a j).h ((a j).arg i))) :
    PrincipalGermRows T S B P Q D := by
  refine ⟨U, N, m, g, exp, ?_⟩
  have ig : OnPriorTriplets (StableGermAssertion Q) t.kind t.dimSC :=
    prior_stable_germs_of_stability ih dev
  have hs := fun j : I => (a j).tends.eventually (ig (a j).s (a j).prior (a j).A
    (a j).rows (a j).system (a j).d (a j).u (a j).h (a j).contains (a j).selected)
  filter_upwards [eq, eventually_all.mpr hs] with i he hi
  rw [he]
  exact Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => (a j).stable i _ (hi j))

variable {K : Type} [Finite K] {r : RowLaws.{0}} (I : T.InductionTable r.toDescentLaws K)
  (z : Z) {A : Type} {Y : A → SourceSpace F} (R : ∀ i, SourceLevi M (Y i))

set_option maxHeartbeats 800000 in
/-- Only membership in the sum of the parabolic and stable subspaces is
used from elliptic support, with no change of the ambient basis. -/
def of_elliptic (supp : EllipticUnipotentStableGermSupportStatement)
    (proper : L.L.IsProper) (lm : M.LeviCover Y R) (lx : X.LeviCover I.M I.levi)
    (ind : ∀ i (u : (R i).L.regular), (R i).L.ambient u ∈ L.L.regular →
      Nonempty (StableRegularDescent S B r.toDescentLaws (R i) u))
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (reg : ∀ f ∈ X.elliptic ⊓ stableKernel X.tests (sourceRows X S.ambient),
      ∀ p ∈ L.L.regular, EllipticAt M.α p.val →
        S.integral B (sourceStableRow S.levi p).val f = 0)
    (eqs : S.Equisingular B)
    (gen : stableSourceOver M S.levi (D.param.fibre D.c) ≤
      Submodule.span ℂ (cuspidalStabilityGenerators P S B D r.toDescentLaws))
    (exp : PrincipalExpansion S B D (T.centre z) m g) :
    PrincipalGermRows T S B P Q D := by
  have ig : OnPriorTriplets (StableGermAssertion Q) t.kind t.dimSC :=
    prior_stable_germs_of_stability ih.1 dev
  have hi : LocalInductionHypotheses (StableGermAssertion (priorStable Q t.kind t.dimSC)) t L := by
    constructor
    · exact fun s hs L' S' W' D' U' g' hc hq => ig s hs L' S' W' D' U' g' hc hq.2
    · intro N L' _ S' W' D' U' g' hc hq
      exact False.elim ((lt_irrefl _) (tripletRank_lt_of_tripletPrior hq.1))
  have he := (supp S B D (T.centre z) P (priorStable Q t.kind t.dimSC) r R I.levi
    proper lm lx ind ih hi reg eqs gen N (fun j => priorStableTerm (m j)) g exp).1
  refine ⟨T.centre z, N, m, g, exp, ?_⟩
  filter_upwards [he] with i hi
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hi.1
  exact Submodule.mem_sup.mpr ⟨y, hy.2, x, (Submodule.mem_dualAnnihilator x).mpr
    (fun _ hf => I.parabolicFibre_zero z hf hx), (add_comm _ _).trans hxy⟩

variable (w : PrincipalGermRows T S B P Q D)

include w in
theorem shalika (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement) {f : X.tests.Q}
    (hf : f ∈ T.unsZeroSpace LinearMap.id S.ambient) :
    ∀ᶠ i in sourceRegularNear L D,
      S.integral B (sourceStableRow S.levi i).val f =
        S.integral B (D.ordinary (sourceStableRow S.levi i).val) f := by
  let _ := w.finite
  have ig : OnPriorTriplets (StableGermAssertion Q) t.kind t.dimSC :=
    prior_stable_germs_of_stability ih.1 dev
  have ht := tendsto_sourceStableRow S.levi ((regular F X M L).2 D)
  have hm := eventually_all.mpr fun j : w.N => stable_source_intermediate ih ig B (w.m j)
  filter_upwards [ht.eventually (w.expansion.2 f), ht.eventually hm, w.top] with i he hj hu
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hu
  have hg : w.g (sourceStableRow S.levi i).val f = 0 := by
    rw [← hxy, LinearMap.add_apply, apply_eq_zero_of_mem_stableDual hx hf.2, zero_add]
    exact (Submodule.mem_dualAnnihilator y).mp hy _ hf.1
  rw [he, hg, zero_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
  exact fun j _ => apply_eq_zero_of_mem_stableDual (hj j) hf.2

end PrincipalGermRows

namespace SourceCentre
attribute [local instance] twistedPointTotallyDisconnected testGroup

variable (G : SourceCentre X) (C : SourceCentre M) (H : SourceHeight M)
  {K : Type*} {laws : DescentLaws.{0}}

theorem principal_germs_of_rows
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement)
    (rows : ∀ c, PrincipalGermRows T S B P Q (H.centre c)) (y : HeightImage M.α) :
    (H.stable S.levi).Germs (A := G.unsZeroTests T S.ambient) L
      ((G.projectedTest L (G.unsZeroTests T S.ambient) y).dualMap.comp (S.integral B)) := by
  intro f c
  let q := G.projectedTest L (G.unsZeroTests T S.ambient) y
  have hf : q f ∈ T.unsZeroSpace LinearMap.id S.ambient := by
    have h := G.uns_slice T S.ambient f (leviHeight L.L y)
    rw [T.unsZeroSpace_comap] at h
    exact Submodule.mem_comap.mp h
  obtain ⟨e, hs, hr⟩ :=
    exists_source_stable_interpolant S.levi ((regular F X M L).2 (H.centre c)) (S.integral B)
  obtain ⟨x, hx⟩ := (stableKernel M.tests (sourceRows M S.levi)).mkQ_surjective (e (q f))
  refine ⟨x, ?_, ?_⟩
  · intro δ hd hδ
    have h := hs (q f) ⟨δ, hd⟩ hδ
    rw [← hx] at h
    exact h
  · filter_upwards [hr (q f), (rows c).shalika ih dev regular hf] with i he hi
    rw [← hx] at he
    exact he.trans hi.symm

set_option maxHeartbeats 1000000 in
/-- The principal map on the unstable part of the original test space,
including its compact correction on all character arguments. -/
theorem principal_formula_of_rows (Y : SourceHeight X) (e : Inclusion G C L)
    (D : K → PrincipalDescent laws P S B)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement)
    (rows : ∀ c, PrincipalGermRows T S B P Q (H.centre c))
    (m : StableCompactModification L.L.regular G.compactTests C.tests
      (fun p => (C.orbitals (H.stable S.levi)).orbital p.val))
    (hr : ∀ f p, m.Sr f p =
      S.integral B (stableRow M.tests (sourceRows M S.levi) p.val) (G.inputAt L p.val f))
    (hs : ∃ φ, m.stab = φ ∘ₗ G.stableImage Y S.ambient)
    (hZ : Function.Surjective e.lift)
    (hb : e.CompactRow H (G.unsZeroTests T S.ambient) (fun f => m.Shat f.val)) :
    ∃! W : C.characterGeom (H.stable S.levi) →ₗ[ℂ] Module.Dual ℂ (G.unsZeroTests T S.ambient),
      (∀ δ : arguments (H.stable S.levi), W ((C.projectCharacter (H.stable S.levi)).rangeRestrict δ) =
        G.principalValue H T S B δ.val) ∧
      ∃! ε : G.unsZeroTests T S.ambient →ₗ[ℂ] C.cuspidal (H.stable S.levi) (fun k => (D k).levi),
        (∀ d f, C.extendCharacter (H.stable S.levi) d (ε f).val = W d f) ∧
        ∃ κ, C.Realizes (A := G.unsZeroTests T S.ambient) (H.stable S.levi)
          (fun k => (D k).levi) L (G.principalValue H T S B)
          (m.θM.comp (G.unsZeroTests T S.ambient).subtype) ε κ ∧
          ∀ d : C.characterGeom (H.stable S.levi), ∀ f, W d f = d.val (κ f) -
            C.extendCharacter (H.stable S.levi) d ((C.orbitals (H.stable S.levi)).classOf
              (m.θM f.val)) := by
  let m' := m.precomp (G.unsZeroTests T S.ambient).subtype
  have hz (f : G.unsZeroTests T S.ambient) : m'.stab f = 0 := by
    obtain ⟨φ, hφ⟩ := hs
    have hf := (G.unsZeroTests_eq T Y S.ambient).le f.property
    have hu := LinearMap.mem_ker.mp hf.2
    exact (LinearMap.congr_fun hφ f.val).trans ((congrArg φ hu).trans (map_zero φ))
  have hreg (f : G.unsZeroTests T S.ambient) (p : L.L.regular) :
      S.integral B ((H.stable S.levi).row p.val) (G.inputAt L p.val f.val) +
        (H.stable S.levi).eval p.val (C.values (m'.θM f)) = m'.Shat f p := by
    have h := m'.add_eval_θM (f := f) (fun _ _ _ => hz f) p
    change m.Sr f.val p + _ = _ at h
    rw [hr] at h
    exact h
  obtain ⟨ε, ⟨κ, h⟩, _⟩ := G.existsUnique_projected C H e hZ (H.stable S.levi)
    (fun k => (D k).levi) (G.unsZeroTests T S.ambient) (S.integral B) m'.θM
    (selectedHeight_section (twistedHeight M.α) C.Z) (C.stable_compatible H S.levi)
    (Evaluations.stable_separates L H S.levi) (G.principal_germs_of_rows H ih dev regular rows)
    m'.Shat hb hreg (fun f k p =>
      (D k).vanish ih p _ (G.inputAt_unstable L T S.ambient ((D k).levi.L.ambient p) f))
  refine ⟨h.descend, ⟨h.descend_project, ε, ⟨h.character_value, κ, h, h.character_correction⟩,
    ?_⟩, ?_⟩
  · intro ε' he
    exact LinearMap.ext fun f => Subtype.ext (C.character_ext (H.stable S.levi) fun d =>
      (he.1 d f).trans (h.character_value d f).symm)
  · intro W hw
    refine LinearMap.ext fun d => ?_
    obtain ⟨δ,rfl⟩ := LinearMap.range_eq_top.mp
      (C.projectCharacter (H.stable S.levi)).range_rangeRestrict d
    exact (hw.1 δ).trans (h.descend_project δ).symm

end SourceCentre
end Langlands.Stabilization.Geometric
