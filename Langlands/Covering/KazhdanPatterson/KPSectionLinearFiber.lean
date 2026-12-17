import Langlands.Covering.KazhdanPatterson.KPSectionFiberSum
import Langlands.Covering.KazhdanPatterson.KPArchPowerFactors
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCuspidal
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.Analysis.TraceClassHilbertSchmidtProof

/-! # Level smoothing on the canonical linear cuspidal space -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open Global Global.AdelicGroupPoints GroupScheme Global.RestrictionSplitCentre
open Automorphic Automorphic.GroupSchemeFunctions TraceFormula Analysis.OperatorIdeals
open Global.PositiveRealTorus HarmonicAnalysis Hecke ProductAssembly
open _root_.MeasureTheory.Measure NumberField

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type) [Field K] [NumberField K] (r : ℕ)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin r)
local notation "E" => AdelicGroupPoints K GLG
local notation "T" => InfiniteAdelicGL K r
local notation "B" => FiniteAdelicGL K r
local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph K r
local notation "e" => (eGL).trans (AdelicGL.split K r)

/-- Read the product of the infinite and finite matrix groups in group scheme coordinates. -/
def schemeAssembly : ProductAssembly T B E :=
  ⟨(e).symm.toMonoidHom, (e).symm.toHomeomorph.isProperMap, (e).symm.surjective⟩

local notation "q" => schemeAssembly K r

theorem schemeAssembly_apply (a : T) (b : B) :
    (eGL) ((q).hom (a,b)) = AdelicGL.pair K r a b := (eGL).apply_symm_apply _

@[instance_reducible] def schemeAssembly_unique : Unique (q).hom.ker := by
  refine ⟨⟨1⟩, fun x => Subtype.ext ((e).symm.injective ?_)⟩
  exact (MonoidHom.mem_ker.mp x.property).trans (map_one (e).symm).symm

theorem linearFiber_test [Fintype (q).hom.ker] {f : T → ℂ}
    (hs : f ∈ ArchimedeanGL.smoothFunctions K r) (hk : HasCompactSupport f)
    (g : SchwartzBruhat B) : IsAdelicTestFunction K GLG ((q).fiberSum f g) := by
  let := schemeAssembly_unique K r
  let a : ArchimedeanGL.SmoothCompactKernel K r := ⟨⟨f,hs⟩,hk⟩
  let b : CompactFiniteGLTest K r := ⟨⟨g,g.locallyConstant⟩,g.hasCompactSupport⟩
  have he : (q).fiberSum f g = fun y => adelicTestTensor K r a b ((eGL) y) := by
    funext y
    obtain ⟨p,rfl⟩ := (q).onto y
    rw [fiberSum_apply, Fintype.sum_unique]
    change f (1 * p.1) * g (1 * p.2) = f ((e) ((e).symm p)).1 * g ((e) ((e).symm p)).2
    rw [one_mul,one_mul,(e).apply_symm_apply]
  rw [he]
  exact isAdelicTestFunction_adelicTestTensor K r a b

local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "hn" => norm_canonicalL2RightAction hGL
local notation "hc" => continuous_canonicalL2RightAction_orbit hGL

private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe

theorem linearCusp_invariant (y : E) : ∀ x ∈ Cusp, R y x ∈ Cusp := fun _ hx =>
  (canonicalFullAEL2CuspidalSubrepresentation K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).apply_mem_toSubmodule y hx

/-- Smooth compact products with normalized finite indicators give Hilbert–Schmidt
operators on the canonical cuspidal subspace. -/
theorem linearLevelSmoothing [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    [LocallyCompactSpace T] [T2Space T] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] [LocallyCompactSpace B]
    (dm : Measure T) (db : Measure B) [IsHaarMeasure dm] [IsHaarMeasure db]
    {F : ℕ → T → ℂ} {c : ℝ} (h : IsScaledPowerFamily dm F c)
    (hs : F 0 ∈ ArchimedeanGL.smoothFunctions K r) :
    (q).HasLevelSmoothing dm db R hn hc h Cusp (linearCusp_invariant K r) := by
  let := schemeAssembly_unique K r
  let := Fintype.ofSubsingleton (1 : (q).hom.ker)
  apply (q).levelSmoothing_of_fiberSum dm db Measure.haar R hn hc h Cusp (linearCusp_invariant K r)
  intro U hU S hS
  let g := HeckeAlgebra.toTestFunction db (HeckeAlgebra.normalizedIndicator db U hU)
  let k := (q).fiberSum (F 0) g
  have ht : IsAdelicTestFunction K GLG k := linearFiber_test K r hs h.2.2.1 g
  have hi : Integrable k Measure.haar := ht.1.1.integrable_of_hasCompactSupport ht.2.1
  have he : kpCanonicalCuspidalCompression K GLG parabolicDynamic hGL k hi = S := by
    ext1 w
    change (Cusp).orthogonalProjectionOnto (canonicalIntegratedAction K GLG hGL k hi w.val) = S w
    rw [show canonicalIntegratedAction K GLG hGL k hi w.val = (S w).val from (hS w).symm]
    exact (Cusp).orthogonalProjectionOnto_mem_subspace_eq_self (S w)
  rw [← he]
  exact isHilbertSchmidt_of_isTraceClass _
    (kpCanonicalCuspidalCompression_traceClass K GLG parabolicDynamic hGL k hi ht)

open scoped Classical in
theorem archLinearPower_smooth [IsTotallyComplex K] [MeasurableSpace (GeneralLinear r ℂ)]
    [BorelSpace (GeneralLinear r ℂ)] (m : Measure (GeneralLinear r ℂ)) [IsHaarMeasure m]
    (n : ℕ) [NeZero n] (s : NumberField.InfinitePlace K → ℝ) (i : ℕ) :
    archLinearPower m n s i ∈ ArchimedeanGL.smoothFunctions K r := by
  let f (v : NumberField.InfinitePlace K) := fun x : T => ComplexPlace.linearPower (IsTotallyComplex.isComplex v)
    m n (s v) i (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x)
  exact prod_mem_archimedeanSmoothFunctions Finset.univ f fun v _ =>
    (ComplexPlace.linearPower_input (IsTotallyComplex.isComplex v) m n (s v) i).2.2

end Langlands.KazhdanPatterson.KPArchRadial
