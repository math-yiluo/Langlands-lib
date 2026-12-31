import Langlands.Stabilization.Geometric.LocalOrdinaryFormula
import Langlands.Stabilization.Ordinary.Local.NoncentralGermComparison
import Langlands.Stabilization.Ordinary.Local.RegularEquisingular

/-! # Ordinary germ rows for the cuspidal difference -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped CategoryTheory.MonObj Pointwise
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {Z J : Type} {t : LocalTriplet X} {L : SourceLevi X M}
  {T : TranslatedUnipotent X Z J} {a : ComparisonInputs t L}
  {P : ComparisonDomain} {Q : GermPairDomain} {D : GermCentre M}

/-- Paired source expansions with the top term criterion restricted to
the parabolic null space. The ambient centre can vary with the Levi centre. -/
structure OrdinaryGermRows (T : TranslatedUnipotent X Z J) (a : ComparisonInputs t L)
    (P : ComparisonDomain) (Q : GermPairDomain) (D : GermCentre M) where
  U : GermCentre X
  N : Type
  [finite : Fintype N]
  m : N → GermPairTerm P Q t L D
  gE : Dist M.tests →ₗ[ℂ] Dist X.tests
  g : Dist M.tests →ₗ[ℂ] Dist X.tests
  expansion : PairedGermExpansion a U m gE g
  top : ∀ f ∈ T.zeroSpace LinearMap.id, SourceTopTerms Q t L D U gE g f

attribute [instance] OrdinaryGermRows.finite

namespace OrdinaryGermRows

variable {U : GermCentre X} {N : Type} [Fintype N] {m : N → GermPairTerm P Q t L D}
  {gE g : Dist M.tests →ₗ[ℂ] Dist X.tests}

/-- In particular this applies to the translated elliptic coefficient comparison. -/
def of_top [Fintype J] (exp : PairedGermExpansion a U m gE g)
    (h : T.OrdinaryTop Q t L D gE g U) : OrdinaryGermRows T a P Q D where
  U := U
  N := N
  m := m
  gE := gE
  g := g
  expansion := exp
  top := by
    intro f hf
    cases h with
    | descent _ b h₁ h₂ => exact .descent b h₁ h₂
    | central z h₁ h₂ h₃ =>
      exact T.ordinaryCentral (Q := Q) (t := t) (L := L) LinearMap.id z h₁ h₂ h₃ hf

/-- A common supported representative compares in every coordinate.
The coefficient criterion then has empty exceptional set. -/
theorem common (exp : PairedGermExpansion a U m g g) (f : X.tests.Q) :
    SourceTopTerms Q t L D U g g f := by
  have : FiniteDimensional ℂ (supportedOn X.tests U.index {U.c}) := by
    rw [← geometricAt_regularNear _ _ _ (finite_singleton U.c)]
    exact (Submodule.finite_dualAnnihilator_iff (W := vanishing X.tests
      (regularNear X.tests U.index {U.c}))).mpr U.finite
  exact .central (Module.finBasis ℂ _) exp.1.1 exp.2.1 univ
    (fun _ _ => Eventually.of_forall fun _ => rfl) (fun j hj => (hj (mem_univ j)).elim)

set_option maxHeartbeats 800000 in
/-- Build the rows using centralizer families on the individual stable
fibres, without postulating an endoscopic top representative. -/
def of_noncentral (T : TranslatedUnipotent X Z J) (cmp : NoncentralGermComparisonStatement)
    (a : ComparisonInputs t L) (U : GermCentre X) (m : N → GermPairTerm P Q t L D)
    (K : ∀ k : a.invariant.Λ, InvariantInputs (a.invariant.levis k).upper)
    (u : ∀ k : a.invariant.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (a.invariant.levis k).Y)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (raw : RawOrbitalExpansion a.invariant D K u U g)
    (lower : LowerGermRecursion a.invariant D K u)
    (proper : invariantProperTerms a.invariant K u =ᶠ[D.near (equisingularSupport L)]
      (a.invariant.integral.comp D.ordinary + invariantMiddle m : Dist M.tests →ₗ[ℂ] Dist X.tests))
    (B : a.E.Fibres) (d : ∀ i, (B i).T → D.param.T)
    (R h : ∀ i j, Dist (a.E.levi i).Y.tests →ₗ[ℂ] Dist ((a.E.ambient i).E.target j).Y.tests)
    (maps : ∀ i, FibreGermMap D (a.E.levi i) (B i) (d i))
    (charts : ∀ i,
      let l := equisingularNear (a.E.levi i).Y.tests
        (stableTests (a.E.levi i).Y.s (B i).Q).index (d i ⁻¹' {D.c})
        (d i ⁻¹' equisingularValues L D)
      TargetGermCharts U (a.E.ambient i).E.entry l
        (fun j => (a.stable i j).exists_extend.choose) (R i) (h i) ∧
      ProperGermFibres a m i l (R i))
    (fam : ∀ i, EllipticGermFamilies a.invariant D U K u (a.E.ambient i) (B i) (d i) (h i)) :
    OrdinaryGermRows T a P Q D :=
  let e := (cmp a D U m K u g raw lower proper B d R h maps charts fam).2.1
  ⟨U, N, m, g, g, e, fun f _ => common e f⟩

variable (b : OrdinaryGermRows T a P Q D)

include b in
theorem shalika (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement) {f : X.tests.Q} (hf : f ∈ T.zeroSpace LinearMap.id) :
    ∀ᶠ i in sourceRegularNear L D,
      weightedDefect a (M.tests.eval i) f = weightedDefect a (D.ordinary (M.tests.eval i)) f :=
  weightedDefect_source_germ ih (prior_germs_of_comparison ih.1 dev) ((regular F X M L).2 D)
    b.expansion f (b.top f hf)

end OrdinaryGermRows

namespace SourceCentre
attribute [local instance] twistedPointTotallyDisconnected testGroup

variable (G : SourceCentre X) (C : SourceCentre M) (H : SourceHeight M)
  {K : Type*} {laws : DescentLaws.{0}}

theorem ordinary_germs_of_rows
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement)
    (rows : ∀ c, OrdinaryGermRows T a P Q (H.centre c)) (y : HeightImage M.α) :
    H.ordinary.Germs (A := G.zeroTests T) L
      ((G.projectedTest L (G.zeroTests T) y).dualMap.comp (weightedDefect a)) := by
  refine Evaluations.ordinary_germs (A := G.zeroTests T) (H := H)
    _ a ih dev (fun c => (regular F X M L).2 (H.centre c)) ?_
  intro c
  let b := rows c
  refine ⟨b.U, b.N, b.finite, b.m, b.gE, b.g, b.expansion, fun f => b.top _ ?_⟩
  have hf := G.zero_slice T f (leviHeight L.L y)
  rw [T.zeroSpace_comap] at hf
  exact Submodule.mem_comap.mp hf

set_option maxHeartbeats 1000000 in
/-- From centrewise rows to (3.1) and the compact correction identity
on all character distributions. -/
theorem ordinary_formula_of_rows
    (e : Inclusion G C L) (D : K → OrdinaryDescent laws P a)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (regular : RegularEquisingularStatement)
    (rows : ∀ c, OrdinaryGermRows T a P Q (H.centre c))
    (r : e.RecursionTranslation a.invariant)
    (m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C.tests
      (fun p => (C.orbitals H.ordinary).orbital p.val))
    (ho : ∀ f p, m.I f p = a.invariant.integral (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (he : ∀ f p, m.IE f p = a.E.integral a.stable (M.tests.eval p.val) (G.inputAt L p.val f.val))
    (hZ : Function.Surjective e.lift)
    (bo : e.CompactRow H (G.zeroTests T) m.Ihat)
    (be : e.CompactRow H (G.zeroTests T) m.IhatE) :
    ∃! w : OrdinaryIntegrals G C H T a,
      ∃! ε : G.zeroTests T →ₗ[ℂ] C.cuspidal H.ordinary (fun k => (D k).levi),
        w.Evaluates ε ∧ ∃ κ, C.Realizes (A := G.zeroTests T) H.ordinary
          (fun k => (D k).levi) L (G.ordinaryValue H T a) m.correction ε κ ∧
          ∀ d : C.characterGeom H.ordinary, ∀ f, w.IE d f - w.I d f = d.val (κ f) -
            (C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θME f)) -
              C.extendCharacter H.ordinary d ((C.orbitals H.ordinary).classOf (m.θM f))) := by
  have hreg (f : G.zeroTests T) (p : L.L.regular) :
      weightedDefect a (H.ordinary.row p.val) (G.inputAt L p.val f.val) +
        H.ordinary.eval p.val (C.values (m.correction f)) = m.supplementary f p := by
    have h := m.add_eval_correction f p
    rw [he, ho] at h
    exact h
  obtain ⟨ε, ⟨κ, h⟩, _⟩ := G.existsUnique_projected C H e hZ H.ordinary
    (fun k => (D k).levi) (G.zeroTests T) (weightedDefect a) m.correction
    (selectedHeight_section (twistedHeight M.α) C.Z) (C.ordinary_compatible H)
    (Evaluations.ordinary_separates L H) (G.ordinary_germs_of_rows H ih dev regular rows)
    m.supplementary (be.sub bo) hreg (fun f k p =>
      LinearMap.congr_fun ((D k).vanish ih p) (G.inputAt L ((D k).levi.L.ambient p) f.val))
  let w : OrdinaryIntegrals G C H T a :=
    ⟨characterIntegral (r.translates.ker_le H (G.zeroTests T)),
      characterIntegral (h.endoscopic_ker r), characterIntegral_project _,
      characterIntegral_project _⟩
  have hw : w.Evaluates ε := h.ordinary_character r
  exact ⟨w, ⟨ε, ⟨hw, κ, h, (hw.corrected_iff m κ).mp h.corrected⟩,
    fun _ h' => h'.1.unique hw⟩, fun v _ => v.unique w⟩

end SourceCentre
end Langlands.Stabilization.Geometric
