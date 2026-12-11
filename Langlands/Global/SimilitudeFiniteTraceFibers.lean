import Langlands.Analysis.Local.QuotientFiberMass
import Langlands.Global.SimilitudeFiniteCylinderTopology
import Langlands.Global.SimilitudeLocalSpecialUnitaryTraceHaar

/-! # Kernel fibers of finite trace cylinders -/

noncomputable section

open Function Metric Module NumberField Set
open Langlands.Algebra Langlands.Global Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.QuotientIntegration
open scoped Pointwise TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution

private theorem rightCosetFiber_mul_subgroup {G T : Type*} [Group G] [Group T]
    (f : G →* T) (J : Subgroup f.ker) {Z : Set G} (hZ : InjOn f Z)
    {g : G} (hg : g ∈ (Subtype.val '' (J : Set f.ker)) * Z) :
    rightCosetFiber f.ker ((Subtype.val '' (J : Set f.ker)) * Z) g = J := by
  obtain ⟨_, ⟨j, hj, rfl⟩, z, hz, rfl⟩ := Set.mem_mul.mp hg
  have hk (k : f.ker) : f k.val = 1 := k.property
  ext k
  change k.val * (j.val * z) ∈ (Subtype.val '' (J : Set f.ker)) * Z ↔ k ∈ J
  constructor
  · intro hm
    obtain ⟨_, ⟨l, hl, rfl⟩, y, hy, heq⟩ := Set.mem_mul.mp hm
    have hfy : f y = f z := by
      simpa only [_root_.map_mul, hk, one_mul] using congrArg f heq
    obtain rfl := hZ hy hz hfy
    have hkj : k * j = l :=
      Subtype.ext (mul_right_cancel ((mul_assoc _ _ _).trans heq.symm))
    have hmem : (k * j) * j⁻¹ ∈ J := J.mul_mem (hkj.symm ▸ hl) (J.inv_mem hj)
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hmem
  · intro hm
    exact Set.mem_mul.mpr
      ⟨(k * j).val, ⟨k * j, J.mul_mem hm hj, rfl⟩, z, hz, mul_assoc _ _ _⟩

private theorem rightCosetFiber_subgroup {G T : Type*} [Group G] [Group T]
    (f : G →* T) (J : Subgroup G) {g : G} (hg : g ∈ J) :
    rightCosetFiber f.ker (J : Set G) g = (J.subgroupOf f.ker : Set f.ker) := by
  ext k
  change k.val * g ∈ J ↔ k.val ∈ J
  constructor
  · intro h
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using J.mul_mem h (J.inv_mem hg)
  · exact fun h => J.mul_mem h hg

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [Nontrivial B]
  (σ : AlgebraInvolution ℚ B)

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "A" v:max => (K v ⊗[ℚ] B)
local notation "L" v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange σ (K v))
local notation "G" v:max => AlgebraInvolution.similitudes (AlgebraInvolution.baseChange σ (K v))
local notation "K₁" Λ:max v:max =>
  AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
    (localCompletedOrder Λ v) 1

private local instance (v : V) : TopologicalSpace (A v) := moduleTopology (K v) _
private local instance (v : V) : Algebra ℚ (K v) := inferInstance
private local instance (v : V) : Algebra (K v) (A v) := inferInstance
private local instance (v : V) : NontriviallyNormedField (K v) := completionNormedField v
private local instance (v : V) : NormedRing (A v) :=
  leftRegularNormedRing (finBasis (K v) (A v))
private local instance (v : V) : NormedAlgebra (K v) (A v) :=
  leftRegularNormedAlgebra (finBasis (K v) (A v))
private local instance (v : V) : IsUltrametricDist (A v) :=
  leftRegularNormedRing_ultrametric (finBasis (K v) (A v))

attribute [local instance 2000] LieRing.ofAssociativeRing

section Local

variable [IsSimpleRing B]

set_option maxHeartbeats 650000 in
/-- Every kernel fiber in a split trace box is its special unitary
norm congruence subgroup in right-coset coordinates. -/
theorem rightCosetFiber_localSplitTraceChartImage
    (v : V) {T : Type*} [Group T] {f : (σ.baseChange (K v)).similitudes →* T}
    {r : ℝ} {hr : 0 < r} {hr₁ : r < 1}
    {e : closedBall (0 : L v) r ≃ₜ (σ.baseChange (K v)).normSimilitudeCongruence hr.le hr₁}
    (h : σ.IsLocalNormMultiplierTraceBox v hr hr₁ e f)
    {g : G v} (hg : g ∈ σ.localSplitTraceChartImage v hr hr₁ e) :
    rightCosetFiber f.ker (σ.localSplitTraceChartImage v hr hr₁ e) g =
      (((σ.baseChange (K v)).normSimilitudeKernelCongruence f hr hr₁).toSubgroup :
        Set f.ker) := by
  let τ := σ.baseChange (K v)
  let J := (τ.normSimilitudeKernelCongruence f hr hr₁).toSubgroup
  have hsubset :
      σ.localSpecialUnitaryTraceChartImage v hr hr₁ e ⊆ Set.range (Subtype.val : f.ker → G v) :=
    fun x hx => ⟨⟨x, h.subset_ker hx⟩, rfl⟩
  have hJ : Subtype.val '' (J : Set f.ker) =
      σ.localSpecialUnitaryTraceChartImage v hr hr₁ e := by
    rw [show (J : Set f.ker) = _ from
      (σ.preimage_localSpecialUnitaryTraceChartImage v f hr hr₁ e h.kernel_iff).symm]
    exact image_preimage_eq_of_subset hsubset
  rw [h.eq_mul, ← hJ] at hg ⊢
  exact rightCosetFiber_mul_subgroup f J h.injOn hg

end Local

section Cylinder

variable {T : Type*} [Group T] {Tᵥ : V → Type*} [∀ v, Group (Tᵥ v)]
  (p : σ.FiniteAdelicPoints →* T) (pᵥ : ∀ v : V, σ.Points (K v) →* Tᵥ v)
  (hker : ∀ (v : V) (x : p.ker), pᵥ v (σ.finiteLocalMap v x.val) = 1)

/-- Evaluation at a finite place restricted to the kernel of an adelic homomorphism. -/
def finiteLocalKernelMap (v : V) : p.ker →* (pᵥ v).ker :=
  ((σ.finiteLocalMap v).toMonoidHom.comp p.ker.subtype).codRestrict _ (hker v)

/-- The subgroup of the adelic kernel cut out by local kernel levels. -/
def finiteLocalCylinderKernelLevel (J : ∀ v : V, Subgroup (pᵥ v).ker) : Subgroup p.ker :=
  ⨅ v : V, (J v).comap (σ.finiteLocalKernelMap p pᵥ hker v)

omit [Nontrivial B] in
/-- Constant local right-coset fibers combine into the corresponding cylinder
in the finite adelic kernel. -/
theorem rightCosetFiber_finiteLocalCylinder
    (U : ∀ v : V, Set (σ.Points (K v))) (J : ∀ v : V, Subgroup (pᵥ v).ker)
    (hU : ∀ (v : V) (x : σ.Points (K v)), x ∈ U v →
      rightCosetFiber (pᵥ v).ker (U v) x = (J v : Set (pᵥ v).ker))
    {g : σ.FiniteAdelicPoints} (hg : g ∈ σ.finiteLocalCylinder U) :
    rightCosetFiber p.ker (σ.finiteLocalCylinder U) g =
      (σ.finiteLocalCylinderKernelLevel p pᵥ hker J : Set p.ker) := by
  ext k
  change (∀ v, σ.finiteLocalMap v (k.val * g) ∈ U v) ↔
    k ∈ σ.finiteLocalCylinderKernelLevel p pᵥ hker J
  simp only [finiteLocalCylinderKernelLevel, Subgroup.mem_iInf, Subgroup.mem_comap]
  apply forall_congr' fun v => ?_
  have hmul : σ.finiteLocalMap v (k.val * g) =
      (σ.finiteLocalKernelMap p pᵥ hker v k).val * σ.finiteLocalMap v g :=
    _root_.map_mul (σ.finiteLocalMap v) _ _
  rw [hmul]
  exact Set.ext_iff.mp (hU v (σ.finiteLocalMap v g) (hg v)) _

variable (Λ : Subring B) (s : Finset V) (r : V → ℝ)
  (hr : ∀ v, 0 < r v) (hr₁ : ∀ v, r v < 1)

/-- At an exceptional place use the kernel norm congruence level. At every
other place use the intersection of the kernel with the completed order group. -/
def finiteCylinderLocalKernelLevel (v : V) : Subgroup (pᵥ v).ker := by
  classical
  exact if v ∈ s then
    ((σ.baseChange (K v)).normSimilitudeKernelCongruence (pᵥ v) (hr v) (hr₁ v)).toSubgroup
  else (K₁ Λ v).subgroupOf (pᵥ v).ker

variable [IsSimpleRing B]

/-- A finite cylinder of split charts and order levels has a single kernel
fiber subgroup throughout the cylinder. -/
theorem rightCosetFiber_finiteCylinderLevels
    (e : ∀ v : V, closedBall (0 : L v) (r v) ≃ₜ
      (σ.baseChange (K v)).normSimilitudeCongruence (hr v).le (hr₁ v))
    (he : ∀ v : V, σ.IsLocalNormMultiplierTraceBox v (hr v) (hr₁ v) (e v) (pᵥ v))
    {g : σ.FiniteAdelicPoints}
    (hg : g ∈ σ.finiteLocalCylinder (σ.finiteCylinderLevels Λ s
      (fun v => σ.localSplitTraceChartImage v (hr v) (hr₁ v) (e v)))) :
    rightCosetFiber p.ker (σ.finiteLocalCylinder (σ.finiteCylinderLevels Λ s
      (fun v => σ.localSplitTraceChartImage v (hr v) (hr₁ v) (e v)))) g =
      (σ.finiteLocalCylinderKernelLevel p pᵥ hker
        (σ.finiteCylinderLocalKernelLevel pᵥ Λ s r hr hr₁) : Set p.ker) := by
  refine σ.rightCosetFiber_finiteLocalCylinder p pᵥ hker _ _ (fun v x hx => ?_) hg
  unfold finiteCylinderLevels at hx ⊢
  unfold finiteCylinderLocalKernelLevel
  by_cases hv : v ∈ s
  · rw [ite_eq_left hv] at hx ⊢
    rw [ite_eq_left hv]
    exact σ.rightCosetFiber_localSplitTraceChartImage v (he v) hx
  · rw [ite_eq_right hv] at hx ⊢
    rw [ite_eq_right hv]
    exact rightCosetFiber_subgroup (pᵥ v) (K₁ Λ v) hx

end Cylinder

end Langlands.Shimura.AlgebraInvolution
