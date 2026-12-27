import Langlands.Stabilization.Global.HeckeCoverage
import Langlands.Stabilization.Global.HeckeParameterSplit
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Spectral.AdelicTransferTraceProof
import Langlands.Stabilization.Spectral.AdelicUnitTestProof
import Langlands.Stabilization.Global.HeckeOrdinarySumProof
import Langlands.Stabilization.Global.HeckeComponentProof
import Langlands.Stabilization.Global.HeckeProperProof
import Langlands.Stabilization.Global.HeckeDictionaryProof
import Langlands.Stabilization.Global.HeckeRegroupProof
import Langlands.Stabilization.Global.HeckeSizeProof
import Langlands.Stabilization.Spectral.AdelicDiscreteDecompositionProof
import Langlands.Stabilization.Spectral.AdelicTransferRealizationProof
import Langlands.Stabilization.Spectral.AdelicLevelSumProof
import Langlands.Stabilization.Spectral.AdelicUnitSumProof

/-! # Matching the recursive ordinary systems from the data at each site -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global.HeckeDiagram
open Spectral HeckeSpectrum HeckeRegroup HeckeNormalization
open Spectral.AdelicTwist.Stability
universe r u v w

variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}

/-- One fixed ordinary spectrum and one projection of tests at a site.
The injection of proper data identifies the active lists at large levels. -/
structure OrdinaryChart (D : HeckeDiagram A) (i : Idx) where
  [finiteType : LocallyOfFiniteType (D.X i).G.X.hom]
  [affineHom : IsAffineHom (D.X i).G.X.hom]
  twist : AdelicTwist F (D.X i).G
  levels : AdelicLevels F (D.X i).G
  ram : Finset (FinitePlace F)
  index : Type w
  spectrum : AdelicSpectrum.{v,w} twist levels ram index
  norms : AdelicSpectralNorms twist
  d : index → ℂ
  finite : spectrum.IsSemiFinite norms d
  stability : twist.Stability
  B : AdelicEndoscopicFamily.{v,w,v,w,0} spectrum
  proper : B.Exhausts true
  inputs : B.Inputs norms
  sizes : PreservesSize B norms
  read : twist.Test → (D.X i).D.space
  dictionary : ∀ φ t, 0 ≤ t →
    Nonempty ((D.C i).Dictionary spectrum norms d t (read φ) φ)
  datum : B.J ↪ ProperClass (A.site i).S
  weight : ∀ j, B.weight j = (D.proper i).iota (datum j)
  active : ∀ᶠ V in atTop, D.active i V = (B.E V).map datum

variable {D : HeckeDiagram A} {i : Idx}
namespace OrdinaryChart

variable (P : OrdinaryChart.{r,u,v,w} D i)

abbrev Test :=
  letI := P.finiteType
  P.twist.Test

def evaluation (φ : P.Test) : Evaluation.{v,w} F :=
  letI := P.finiteType
  ⟨(D.X i).G, P.twist, P.levels, P.ram, P.index, P.spectrum,
    P.norms, P.B.stableCoefficients P.stability P.d, φ⟩

def Reads (y : (D.X i).D.space) (E : Evaluation.{v,w} F) : Prop :=
  letI := P.finiteType
  ∃ φ, P.read φ = y ∧ P.evaluation φ = E

theorem levels_for (φ : P.Test) :
    letI := P.finiteType
    ∃ V, P.ram ⊆ V ∧ IsUnitOff P.levels.L V φ.val ∧ (D.X i).V ⊆ V ∧
      (∃ f : (D.X i).Level V, includeLevel f = P.read φ) ∧
      D.active i V = (P.B.E V).map P.datum := by
  let _ := P.finiteType
  have hc : IsCompact (TraceFormula.TwistedDiscrete.CanonicalSelectedTrace.outside
      (G := (D.X i).G) P.levels.L ∅ : Set (AdelicGroupPoints F (D.X i).G)) := by
    rw [← P.levels.away_eq]
    exact (P.levels.away ∅).isCompact.image continuous_subtype_val
  have hu := (adelicUnitTest F _ P.twist _ P.levels.compact P.levels.eventual hc).1 φ
  exact ((eventually_ge_atTop P.ram).and (hu.and ((eventually_ge_atTop (D.X i).V).and
    (((D.X i).eventually_atLevel heckeLevels (P.read φ)).and P.active)))).exists

theorem exists_matching (φ : P.Test) {V : Finset (FinitePlace F)}
    (hr : P.ram ⊆ V) (hu : IsUnitOff P.levels.L V φ.val) :
    letI := P.finiteType
    ∃ g : Tests P.B, Matching P.B V φ g := by
  let _ := P.finiteType
  let _ := P.affineHom
  have he (j : P.B.J) : ∃ g, j ∈ P.B.E V → (P.B.source j).tests.IsMatch V φ g := by
    have ht := adelicTransferTrace (P.B.source j).tests (P.B.source j).norms
      (P.B.source j).stable (P.inputs.each j).induction φ
    by_cases hj : j ∈ P.B.E V
    · have hbad := (P.inputs.each j).bad.trans
        (Finset.union_subset hr ((P.B.level V hr j).mp hj))
      obtain ⟨g, hg⟩ := ht.2.1 V hbad hu
      exact ⟨g, fun _ => hg⟩
    · obtain ⟨_, g, _⟩ := ht.1.exists
      exact ⟨g, fun h => absurd h hj⟩
  choose g hg using he
  exact ⟨g, hg⟩

def classes [LocallyOfFiniteType (D.X i).G.X.hom] {V : Finset (FinitePlace F)}
    (hv : D.active i V = (P.B.E V).map P.datum) :
    ↥(P.B.E V) ≃ ↥(D.active i V) :=
  Equiv.ofBijective (fun j => ⟨P.datum j.val, by rw [hv]; exact Finset.mem_map_of_mem _ j.property⟩)
    ⟨fun _ _ h => Subtype.ext (P.datum.injective (congrArg Subtype.val h)), by
      rintro ⟨c, hc⟩
      rw [hv] at hc
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hc
      exact ⟨⟨j, hj⟩, Subtype.ext he⟩⟩

end OrdinaryChart

set_option linter.checkUnivs false in
abbrev ChartFamily (D : HeckeDiagram A) :=
  ∀ i, (A.site i).S.G.toMultipleGroup.IsQuasiSplit → OrdinaryChart.{r,u,v,w} D i

/-- Only immediate successors enter these equations. Both orbital maps
factor through the same quotient, and the next test uses the same stable
coefficients, spectrum and norms as the source. -/
def Linked (P : ChartFamily.{r,u,v,w} D) : Prop :=
  ∀ i hq, let Q := P i hq
    letI := Q.finiteType
    ∀ j : Q.B.J, let M := (Q.B.source j).tests
      let Y := D.X (A.next i (Q.datum j))
      let R := P (A.next i (Q.datum j)) (A.link i (Q.datum j)).target_quasi
      ∃ L : M.target.Q (blocks (places M.bad)) →ₗ[ℂ] (Y.Regular → ℂ),
        (∀ φ, (D.M i (Q.datum j)).orbital (Q.read φ) = L (M.inputs.onTests (M.ordinary φ))) ∧
        ∀ g, ∃ y, R.Reads y (sourceTest Q.B j g) ∧
          Y.stable y = L (M.target.classOf _ (M.stable g))

namespace Linked
variable {P : ChartFamily.{r,u,v,w} D} (h : Linked P)

include h in
theorem children (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (ih : ∀ c y E, (P (A.next i c) (A.link i c).target_quasi).Reads y E →
      Aligned.{r,u,v,w,0} D (A.next i c) y E)
    {V : Finset (FinitePlace F)} (f : (D.X i).Level V) (φ : (P i hq).Test) :
    let Q := P i hq
    letI := Q.finiteType
    includeLevel f = Q.read φ →
    ∀ (hv : D.active i V = (Q.B.E V).map Q.datum) (g : Tests Q.B), Matching Q.B V φ g →
      ∃ y : (D.proper i).Tests, (D.proper i).Matching V f y ∧
      ∀ j : ↥(Q.B.E V), Aligned.{r,u,v,w,0} D (A.next i (Q.classes hv j).val)
        (y (Q.classes hv j).val) (sourceTest Q.B j.val (g j.val)) := by
  intro Q
  let _ := Q.finiteType
  intro hf hv g hg
  let e := Q.classes hv
  have one (j : ↥(Q.B.E V)) :
      ∃ y, (D.M i (e j).val).Matches (includeLevel f) y ∧
        Aligned.{r,u,v,w,0} D (A.next i (e j).val) y (sourceTest Q.B j.val (g j.val)) := by
    obtain ⟨L, hL, hY⟩ := h i hq j.val
    obtain ⟨y, hy, he⟩ := hY (g j.val)
    refine ⟨y, ?_, ih _ _ _ hy⟩
    rw [hf]
    have hm := ((Q.B.source j.val).tests.inputs.matches_iff _ _).mp (hg j.val j.property).adelic
    exact (hL φ).trans ((congrArg L hm).symm.trans he.symm)
  have each (c : ↥(D.active i V)) :
      ∃ y, (D.M i c.val).Matches (includeLevel f) y ∧
        ∀ j, e j = c → Aligned.{r,u,v,w,0} D (A.next i c.val) y
          (sourceTest Q.B j.val (g j.val)) := by
    obtain ⟨j, rfl⟩ := e.surjective c
    obtain ⟨y, hy, hal⟩ := one j
    exact ⟨y, hy, fun k hk => e.injective hk ▸ hal⟩
  choose y hy using each
  let z (c : ProperClass (A.site i).S) : (D.X (A.next i c)).D.space :=
    if hc : c ∈ D.active i V then y ⟨c, hc⟩ else 0
  have hz (c : ↥(D.active i V)) : z c.val = y c := by
    simp only [z, dite_eq_left c.property]
  refine ⟨z, ?_, ?_⟩
  · intro c hc
    change (D.M i c).Matches (includeLevel f) (z c)
    rw [hz ⟨c, hc⟩]
    exact (hy ⟨c, hc⟩).1
  · intro j
    rw [hz (e j)]
    exact (hy (e j)).2 j rfl

include h in
theorem aligned (i : Idx) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (y : (D.X i).D.space) (E : Evaluation.{v,w} F) (he : (P i hq).Reads y E) :
    Aligned.{r,u,v,w,0} D i y E := by
  revert hq y E
  refine (measure A.rank).wf.induction
    (C := fun i => ∀ hq y E, (P i hq).Reads y E → Aligned.{r,u,v,w,0} D i y E) i ?_
  intro i ih hq y E hread
  let Q := P i hq
  let _ := Q.finiteType
  let _ := Q.affineHom
  obtain ⟨φ, rfl, rfl⟩ := hread
  obtain ⟨V, hr, hu, hx, ⟨f, hf⟩, hv⟩ := Q.levels_for φ
  obtain ⟨g, hg⟩ := Q.exists_matching φ hr hu
  obtain ⟨a, ha, hc⟩ := h.children hq
    (fun c => ih _ (A.decrease i c) (A.link i c).target_quasi) f φ hf hv g hg
  let R : OrdinaryStep.{r,u,v,w,0} D i := {
    quasi := hq
    twist := Q.twist
    levels := Q.levels
    ram := Q.ram
    index := Q.index
    spectrum := Q.spectrum
    norms := Q.norms
    d := Q.d
    finite := Q.finite
    stability := Q.stability
    B := Q.B
    proper := Q.proper
    inputs := Q.inputs
    sizes := Q.sizes
    V := V
    good := hr
    φ := φ
    unit := hu
    g := g
    matching := hg
    W := V
    contains := hx
    f := f
    h := a
    ordinaryMatch := ha
    classes := Q.classes hv
    weight := fun j => Q.weight j.val
    dictionary := fun t ht => by rw [hf]; exact Q.dictionary φ t ht }
  exact hf ▸ (Aligned.step R hc : Aligned.{r,u,v,w,0} D i (includeLevel f) (Q.evaluation φ))

end Linked

def OrdinaryChart.StableValues (Q : OrdinaryChart.{r,u,v,w} D i) (φ : Q.Test) : Prop :=
  letI := Q.finiteType
  let x := Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) φ
  (∀ t, 0 ≤ t → D.residual i t (Q.read φ) = (Q.evaluation φ).atSize t) ∧
  (Q.evaluation φ).total = x ∧
  HasSum (fun t : {t : ℝ // 0 ≤ t} => D.residual i t.val (Q.read φ)) x

theorem Linked.stable {P : ChartFamily.{r,u,v,w} D} (h : Linked P) (hd : D.Inputs)
    (i : Idx) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (φ : (P i hq).Test) :
    (P i hq).StableValues φ := by
  let Q := P i hq
  let _ := Q.finiteType
  let _ := Q.affineHom
  have laws : HeckeRegroup.Laws.{v,w,0} :=
    ⟨heckeRegroup, heckeSize, adelicUnitSum, adelicLevelSum, adelicLevelSum,
      adelicTransferRealization, adelicDiscreteDecomposition⟩
  have hr := (heckeOrdinarySum laws heckeComponent heckeProper heckeDictionary D hd).1 i
    (Q.read φ) (Q.evaluation φ) (h.aligned i hq _ _ ⟨φ, rfl, rfl⟩)
  have he := (laws.decompose Q.B Q.norms Q.inputs).2.2.2 Q.stability Q.d
    (Q.spectrum.trace Q.d) Q.proper Q.finite rfl
  have ht : (Q.evaluation φ).total = Q.B.stableDiscrete Q.stability (Q.spectrum.trace Q.d) φ :=
    congrFun he.2.1 φ
  exact ⟨hr.1, ht, ht ▸ hr.2⟩

namespace Twisted
variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (R : D.Twisted B)

/-- The orbital quotient before rescaling, and the stable spectral data
on the first ordinary group. -/
def SourceChart (P : ChartFamily.{r,u,v,w} D) (j : B.J) : Prop :=
  let M := (B.source j).tests
  let Y := D.X (R.site j)
  ∃ L : M.target.Q (blocks (places M.bad)) →ₗ[ℂ] (Y.Regular → ℂ),
    (∀ (f : X.D.space) (φ : T.Test), φ.val = f.val →
      (R.M j).orbital f = L (M.inputs.onTests (M.ordinary φ))) ∧
    ∀ g, ∃ y, (P (R.site j) (R.quasi j)).Reads y (sourceTest B j g) ∧
      Y.stable y = L (M.target.classOf _ (M.stable g))

theorem orbitalCharts_of_linked {P : ChartFamily.{r,u,v,w} D} (h : Linked P)
    {N : AdelicSpectralNorms T} (hB : B.Inputs N) {j : B.J} (hj : R.SourceChart P j)
    {e : Place F → ℂˣ} (he : Contains e (B.source j).tests.bad) : R.OrbitalCharts j e := by
  obtain ⟨L, hl, hy⟩ := hj
  refine ⟨he, L, ?_, ?_⟩
  · intro hv f φ hφ
    obtain ⟨V, g, hm⟩ := (adelicTransferTrace (B.source j).tests (B.source j).norms
      (B.source j).stable (hB.each j).induction φ).1.exists
    have ho := ((B.source j).tests.inputs.matches_iff _ _).mp hm.adelic
    exact (hl f φ hφ).trans (congrArg L (ho.symm.trans (class_of_match hv hm)))
  · intro g
    obtain ⟨y, hr, horb⟩ := hy g
    exact ⟨y, h.aligned _ _ _ _ hr, horb⟩

end Twisted
end Langlands.Stabilization.Global.HeckeDiagram

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup HeckeDiagram
universe r u v w

/-- From a family of ordinary charts with compatibility on individual links,
compare the stable traces and transfer every match on the twisted side. -/
def HeckeAlignmentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} (P : ChartFamily.{r,u,v,w} D), Linked P →
    (∀ i hq (φ : (P i hq).Test),
      Aligned.{r,u,v,w,0} D i ((P i hq).read φ) ((P i hq).evaluation φ) ∧
      (D.Inputs → (P i hq).StableValues φ)) ∧
    ∀ {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
      {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
      {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
      {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (R : D.Twisted B) (N : AdelicSpectralNorms T),
      B.Inputs N → (∀ j, R.SourceChart P j) →
      (∀ j e, HeckeNormalization.Contains e (B.source j).tests.bad → R.OrbitalCharts j e) ∧
      R.Transfers ∧
      (D.Inputs → ∀ (j : B.J) (f : X.D.space) (φ : T.Test), φ.val = f.val →
        ∀ V g, (B.source j).tests.IsMatch V φ g →
        ∃ y, (R.M j).Matches f y ∧
          (∀ t, 0 ≤ t → D.residual (R.site j) t y = (sourceTest B j g).atSize t) ∧
          HasSum (fun t : {t : ℝ // 0 ≤ t} => D.residual (R.site j) t.val y)
            ((B.source j).spectrum.trace (B.source j).stable g))

end Langlands.Stabilization.Global
