import Langlands.Representation.Archimedean.CoverCoefficientVanishing
import Langlands.Representation.Archimedean.CoverIwasawa
import Langlands.Representation.Archimedean.CoverOrbitBasisDerivative
import Langlands.Representation.RealReductive.EnvelopingCenterLaplacian

/-! # Uniqueness for scalar coefficient families on finite central covers -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Filter Function Langlands.Archimedean Langlands.LinearLieGroup Set
open scoped TensorProduct Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} (hp : IsFiniteCentralCover p)
  {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) (C : E → V →ₗ[ℂ] ℂ)
  (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hC : ∀ v, Continuous (fun x => C x v))
  (hD : ∀ x (v : V) (X : R.lieAlgebra),
    HasDerivAt (fun t : ℝ => C (x * R.coverExp p (t • X)) v)
      (C x (D (1 ⊗ₜ[ℝ] X) v)) 0)

local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "A" => UniversalEnvelopingAlgebra.lift ℂ D
local notation "e" => EuclideanSpace.equiv (Fin n) ℝ
local notation "dY" => fun i => D ((1 : ℂ) ⊗ₜ[ℝ] Y i)

/-- The vectors whose scalar chart coefficients vanish throughout `U`. -/
def coverChartCoefficientVanishingSubmodule (g : E) (U : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℂ V :=
  let F := R.coverChartCoefficient p Y C g
  { carrier := {v | ∀ x ∈ U, F (e x) v = 0}
    zero_mem' := fun x _ => map_zero (F (e x))
    add_mem' := fun hv hw x hx => by rw [map_add, hv x hx, hw x hx, add_zero]
    smul_mem' := fun a _ hv x hx => by rw [map_smul, hv x hx, smul_zero] }

variable (W : Submodule ℂ V) [FiniteDimensional ℂ W]
  (hW : ∀ w ∈ W, R.laplacian D Y w ∈ W)
  (hgen : letI : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) V :=
      Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ D).toRingHom
    Submodule.span (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (W : Set V) = ⊤)

set_option maxHeartbeats 800000 in
include hp hC hD hW hgen in
/-- Finite-dimensional enveloping generators stable under the Laplacian
give a common neighborhood of vanishing for the whole coefficient family. -/
theorem eventually_coverChartCoefficient_eq_zero_of_generating {g : E} (hg : C g = 0) :
    ∀ᶠ s in 𝓝 (0 : Fin n → ℝ), R.coverChartCoefficient p Y C g s = 0 := by
  classical
  let F := R.coverChartCoefficient p Y C g
  let b := Module.finBasis ℂ W
  have hb (i : Fin (Module.finrank ℂ W)) :
      ∀ᶠ s in 𝓝 (0 : Fin n → ℝ), F s (b i : V) = 0 := by
    obtain ⟨m, c, hc, hrel⟩ :=
      exists_poly_of_mem_finiteDimensional (R.laplacian D Y) W hW (b i).property
    have ha := R.analyticAt_coverChartCoefficient Y C g hp D hC hD (b i : V) hc hrel
    exact R.eventually_coverChartCoefficient_eq_zero hp Y C g D hC hD hg _ ha
  have he : Tendsto e (𝓝 (0 : EuclideanSpace ℝ (Fin n))) (𝓝 (0 : Fin n → ℝ)) := by
    simpa only [map_zero] using (e).continuous.tendsto 0
  have hJ : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), IsUnit (R.chartJacobian Y (e x)) :=
    (Units.isOpen.preimage ((R.continuous_chartJacobian Y).comp (e).continuous)).mem_nhds (by
      change IsUnit (R.chartJacobian Y (e 0))
      rw [map_zero, R.chartJacobian_zero]
      exact isUnit_one)
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.mp
    ((he.eventually (eventually_all.mpr hb)).and hJ)
  let S := R.coverChartCoefficientVanishingSubmodule (p := p) Y C g U
  have hSW : W ≤ S := by
    intro w hw
    have hsum : (∑ i, b.repr ⟨w, hw⟩ i • (b i : V)) = w := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg W.subtype (b.sum_repr ⟨w, hw⟩)
    rw [← hsum]
    exact S.sum_mem fun i _ x hx => by rw [map_smul, (hU x hx).1 i, smul_zero]
  have hSY (i : Fin n) (v : V) (hv : v ∈ S) : dY i v ∈ S := by
    intro x hx
    have hzero : (fun y => F (e y) v) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.Eventually.mono (hUo.mem_nhds hx) fun y hy => hv y hy
    rw [R.coverChartCoefficient_lie_eq_fderiv Y C g hp D hC hD v i (hU x hx).2,
      hzero.fderiv_eq, fderiv_fun_const]
    rfl
  have hSd (X : R.complexLieAlgebra) (v : V) (hv : v ∈ S) : D X v ∈ S := by
    induction X using TensorProduct.inductionOn with
    | tmul a X =>
      have hX : D ((1 : ℂ) ⊗ₜ[ℝ] X) = ∑ i, (Y.repr X i : ℂ) • dY i := by
        conv_lhs => rw [← Y.sum_repr X]
        exact dπ_one_tmul_sum D (fun i => Y.repr X i) Y
      rw [show a ⊗ₜ[ℝ] X = a • ((1 : ℂ) ⊗ₜ[ℝ] X) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      rw [map_smul, LinearMap.smul_apply, hX, LinearMap.sum_apply]
      exact S.smul_mem a (S.sum_mem fun i _ => S.smul_mem _ (hSY i v hv))
    | add X X' hX hX' =>
      simpa only [map_add, LinearMap.add_apply] using S.add_mem hX hX'
  let B : Subalgebra ℂ 𝔘 :=
    { carrier := {u | ∀ v ∈ S, A u v ∈ S}
      mul_mem' := fun hu hz v hv => by rw [map_mul, Module.End.mul_apply]; exact hu _ (hz _ hv)
      one_mem' := fun v hv => by simpa only [map_one, Module.End.one_apply] using hv
      add_mem' := fun hu hz v hv => by rw [map_add, LinearMap.add_apply]; exact S.add_mem (hu _ hv) (hz _ hv)
      zero_mem' := fun v _ => by simpa only [map_zero, LinearMap.zero_apply] using S.zero_mem
      algebraMap_mem' := fun a v hv => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact S.smul_mem a hv }
  have hB : (⊤ : Subalgebra ℂ 𝔘) ≤ B := by
    rw [← Langlands.Algebra.LieCasimir.enveloping_adjoin_range, Algebra.adjoin_le_iff]
    rintro _ ⟨X, rfl⟩ v hv
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hSd X v hv
  let : Module 𝔘 V := Module.compHom V (A).toRingHom
  change Submodule.span 𝔘 (W : Set V) = ⊤ at hgen
  have hS (v : V) : v ∈ S := by
    have hv : v ∈ Submodule.span 𝔘 (W : Set V) := by rw [hgen]; trivial
    induction hv using Submodule.span_induction with
    | mem w hw => exact hSW hw
    | zero => exact S.zero_mem
    | add _ _ _ _ hu hw => exact S.add_mem hu hw
    | smul a w _ hw => exact (hB (show a ∈ (⊤ : Subalgebra ℂ 𝔘) from trivial)) w hw
  have he' : Tendsto (e).symm (𝓝 (0 : Fin n → ℝ)) (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
    simpa only [map_zero] using (e).symm.continuous.tendsto 0
  filter_upwards [he'.eventually (hUo.mem_nhds hU0)] with s hs
  ext v
  simpa only [(e).apply_symm_apply, LinearMap.zero_apply] using hS v ((e).symm s) hs

set_option maxHeartbeats 500000 in
include hp hC hD hW hgen in
/-- A common zero propagates along every lifted one-parameter subgroup. -/
theorem coverCoefficient_mul_coverExp_eq_zero {g : E} (hg : C g = 0) (X : R.lieAlgebra) :
    C (g * R.coverExp p X) = 0 := by
  let φ (t : ℝ) : E := g * R.coverExp p (t • X)
  have hφ : Continuous φ := continuous_const.mul
    ((R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const))
  have hφ0 : φ 0 = g := by simp [φ, R.coverExp_zero p hp]
  have hφadd (a b : ℝ) : φ (a + b) = φ a * R.coverExp p (b • X) := by
    simp only [φ, ← R.coverOneParameter_apply p hp X, mul_assoc]
    exact congrArg (g * ·) (map_mul (R.coverOneParameter p X)
      (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))
  let S := {t : ℝ | C (φ t) = 0}
  have hclosed : IsClosed S := by
    have hS : S = ⋂ v : V, {t : ℝ | C (φ t) v = 0} := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, LinearMap.ext_iff, LinearMap.zero_apply]
    rw [hS]
    exact isClosed_iInter fun v => isClosed_eq ((hC v).comp hφ) continuous_const
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have hnear := R.eventually_coverChartCoefficient_eq_zero_of_generating hp Y C D hC hD W hW hgen ha
    obtain ⟨c, hc0, hc, hap⟩ := exists_coverOneParameter_factorization R p hp Y X
    have hcf : Tendsto c (𝓝 0) (𝓝 0) := by
      simpa only [hc0] using hc.continuousAt.tendsto
    have hlocal : ∀ᶠ b in 𝓝 (0 : ℝ), a + b ∈ S := by
      filter_upwards [hcf.eventually hnear, hap] with b hb hbp
      have hbp' : R.coverExp p (b • X) = R.coverProductChart p Y (c b) := by
        simpa only [R.coverOneParameter_apply p hp, coverProductChart] using hbp
      change C (φ (a + b)) = 0
      rw [hφadd, hbp']
      exact hb
    have hsub : Tendsto (fun t : ℝ => t - a) (𝓝 a) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => t - a) := continuous_id.sub continuous_const
      simpa only [sub_self] using h.tendsto a
    filter_upwards [hsub.eventually hlocal] with b hb
    simpa only [add_sub_cancel] using hb
  have hS : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, by
    change C (φ 0) = 0
    simpa only [hφ0] using hg⟩
  have h1 : (1 : ℝ) ∈ S := hS ▸ Set.mem_univ _
  change C (φ 1) = 0 at h1
  simpa only [φ, one_smul] using h1

include hp hC hD hW hgen in
/-- For a minimal parabolic pair, vanishing on the lifted maximal compact
and the infinitesimal action determine the coefficient family on the cover. -/
theorem coverCoefficient_eq_zero_of_compact (P : ParabolicPair R)
    (hP : IsMinimalParabolicPair P) (hK : ∀ k : R.coverMaximalCompact p, C k = 0) (g : E) :
    C g = 0 := by
  obtain ⟨k, X, n, rfl⟩ := P.exists_coverKAN p hp hP g
  obtain ⟨Z, hZ⟩ := (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).mp n.property
  have hA : P.coverA p X = R.coverExp p (P.splitLieInclusion X) := by
    rw [ParabolicPair.coverA, R.coverOneParameter_apply p hp, one_smul]
    rfl
  rw [hA, ← hZ]
  apply R.coverCoefficient_mul_coverExp_eq_zero hp Y C D hC hD W hW hgen
  exact R.coverCoefficient_mul_coverExp_eq_zero hp Y C D hC hD W hW hgen (hK k) _

end Langlands.RealReductive.RealReductiveGroup
