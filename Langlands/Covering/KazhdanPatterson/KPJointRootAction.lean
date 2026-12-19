import Langlands.Covering.KazhdanPatterson.KPJointRootTensor
import Langlands.Covering.KazhdanPatterson.KPJointLinearSelected

/-! # Haar normalization of the ordinary tensor action -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 650000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K]
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option quotPrecheck false
local notation "H" => CanonicalL2 K 1
open GeneralLinearGroupPoints ArchimedeanGL ArchimedeanUnitary KPArchRadial RestrictedTensor
open RankTwoMoments AdelicBlockEisensteinGeometry
open scoped CompactlySupported
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "D" => FiniteAdelicGL K (1 + 1)
local notation "G" => AdelicGroupPoints K GLG
local notation "e" => adelicHomeomorph K (1 + 1)
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "M" => standardCompactPoints K (1 + 1)
variable (φ : SmoothCompactKernel K (1 + 1)) (b : CompactFiniteGLTest K (1 + 1))
local notation "u" => kpJointRootTensor φ b
variable [MeasurableSpace (InfiniteAdelicGL K (1 + 1))] [BorelSpace (InfiniteAdelicGL K (1 + 1))]
  (β : Measure (InfiniteAdelicGL K (1 + 1))) [β.IsHaarMeasure]
local notation "X" => integratedKernel β (kpAmbientArchAction K 1) (kpAmbientArchAction_unitary K 1) (kpJointArchRoot φ)
local notation "I" => InfiniteAdelicGL K (1 + 1)
private local instance : SecondCountableTopology I := infiniteGL_secondCountableTopology K (1 + 1)
private local instance : T2Space D := finiteAdelicGL_t2Space K (1 + 1)
private local instance : SecondCountableTopology D :=
  (finiteHomeomorph K (1 + 1)).symm.toHomeomorph.secondCountableTopology
private local instance : LocallyCompactSpace D :=
  (finiteHomeomorph K (1 + 1)).symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
variable [MeasurableSpace (FiniteAdelicGL K (1 + 1))] [BorelSpace (FiniteAdelicGL K (1 + 1))]
    (ν : Measure (FiniteAdelicGL K (1 + 1))) [ν.IsHaarMeasure]

variable (K) in
/-- Archimedean and finite factors assembled on the scheme points of GL₂. -/
def kpJointSchemeAssembly : ProductAssembly I D G :=
  let j := ((e).trans (AdelicGL.split K (1 + 1))).symm
  ⟨j.toMonoidHom, j.toHomeomorph.isProperMap, j.surjective⟩

local notation "q" => kpJointSchemeAssembly K
local notation "r₀" => ((q).scale β ν Measure.haar : ℂ)

omit [MeasurableSpace I] [BorelSpace I] [MeasurableSpace D] [BorelSpace D] in
theorem kpJointRootTensor.value (a : I) (y : D) :
    u ((q).hom (a,y)) = (kpJointArchRoot φ).val.val a * b.val y := by
  let j := (e).trans (AdelicGL.split K (1 + 1))
  change (kpJointArchRoot φ).val.val (j (j.symm (a,y))).1 * b.val (j (j.symm (a,y))).2 = _
  rw [j.apply_symm_apply]

theorem kpJointRootTensor.action (hb : Integrable b.val ν) (x : H) :
    kpJointLinearFinite ν b.val hb (X x) = r₀ • ordinaryAction u x := by
  have ha : Integrable (kpJointArchRoot φ).val.val β :=
    (ArchimedeanGL.continuous K 2 _).integrable_of_hasCompactSupport
      (kpJointArchRoot φ).property
  exact (q).product_integral β ν Measure.haar R (norm_canonicalL2RightAction hGL)
    (continuous_canonicalL2RightAction_orbit hGL) _ ha _ hb _ (u).continuous
    (kpJointRootTensor.value φ b) x

variable [CompactSpace (AdeleQuotient K)]

theorem kpJointRootTensor.square (hb : Integrable b.val ν) (x : H) :
    kpJointLinearFinite ν b.val hb (kpJointArchSquare β φ x) =
      r₀ • (ordinaryAction u * (X).adjoint) x := by
  rw [kpJointArchSquare.integrated, kpJointArchRoot.square, mul_apply_eq_comp]
  exact kpJointRootTensor.action φ b β ν hb ((X).adjoint x)

end Langlands.KazhdanPatterson
