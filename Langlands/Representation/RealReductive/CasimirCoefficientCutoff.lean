import Langlands.Representation.RealReductive.InvariantTestL2
import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.SmoothVectorsLie
import Langlands.Representation.RealReductive.CasimirElement
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Local Casimir equations for cut off matrix coefficients -/

noncomputable section

open Filter Function Langlands.LinearLieGroup Set
open scoped ContDiff Manifold TensorProduct Topology ComplexConjugate

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {π : FrechetRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "D₀" => R.smoothTestFunctions
local notation "I" => 𝓘(ℝ, R.lieAlgebra)

/-- A compactly supported smooth extension of the germ of a smooth function
along a compact set. -/
theorem exists_smoothTest_eqOn_nhds_isCompact {S : Set G} (hS : IsCompact S)
    {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    ∃ (q : D₀) (U : Set G), IsOpen U ∧ S ⊆ U ∧ EqOn (q : G → ℂ) f U := by
  have := R.t2Space
  have := R.secondCountableTopology
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  obtain ⟨t, ht, hSt⟩ := exists_compact_superset hS
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hS.isClosed hSt
  obtain ⟨U, hU, hSU, hχ⟩ := mem_nhdsSet_iff_exists.mp h1
  have hχ' : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => (χ g : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff⟩
  refine ⟨⟨fun g => (χ g : ℂ) * f g, hχ'.mul hf, HasCompactSupport.intro ht ?_⟩,
    U, hU, hSU, ?_⟩
  · intro g hg
    simp [h0 g hg]
  · intro g hg
    change (χ g : ℂ) * f g = _
    rw [show χ g = 1 from hχ hg, Complex.ofReal_one, one_mul]

/-- Matrix coefficient of a smooth compact-finite vector, linear in the vector. -/
def harishChandraCoefficient (R : RealReductiveGroup A G) (π : FrechetRepresentation.{v, w} G)
    (F : π.Space →L[ℂ] ℂ) : harishChandraSpace R π →ₗ[ℂ] (G → ℂ) where
  toFun x g := F (π.action g x)
  map_add' x y := by funext g; simp
  map_smul' c x := by funext g; simp

variable (hHC : IsHarishChandraModuleOf R π ρ dπ)
    (F : π.Space →L[ℂ] ℂ) (L : ℂ →L[ℝ] ℂ)

include hHC in
private theorem invariantTestDerivative_eqOn_coefficient (X : R.lieAlgebra)
    (x : harishChandraSpace R π) (q : D₀) {U : Set G} (hU : IsOpen U)
    (hq : EqOn (q : G → ℂ) (fun g => L (F (π.action g x))) U) :
    EqOn (R.invariantTestDerivative X q : G → ℂ)
      (fun g => L (F (π.action g (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x)))) U := by
  intro g hg
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 ((hasLieDerivativeFrechet_dπ hHC X x).hasDerivAt F g)
  refine (R.hasDerivAt_mul_exp_invariantTestDerivative X q g).unique
    (hd.congr_of_eventuallyEq ?_)
  have hc : Continuous (fun t : ℝ => g * R.exp (t • X)) :=
    continuous_const.mul (R.continuous_exp.comp (continuous_id.smul continuous_const))
  exact (hc.continuousAt.eventually (hU.mem_nhds (by simpa using hg))).mono fun _ ht => hq ht

include hHC in
/-- The Casimir on a test agreeing locally with a real-linear image of a
matrix coefficient acts on the vector in that coefficient. -/
theorem envelopingTestAction_casimir_eqOn_coefficient {N : ℕ} (Y : Fin N → R.lieAlgebra)
    (s : Fin N → ℝ) (x : harishChandraSpace R π) (q : D₀) {U : Set G} (hU : IsOpen U)
    (hq : EqOn (q : G → ℂ) (fun g => L (F (π.action g x))) U) :
    EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ)
      (fun g => L (F (π.action g (UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) x)))) U := by
  intro g hg
  rw [lift_casimir]
  simp only [casimir, map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := invariantTestDerivative_eqOn_coefficient hHC F L (Y i) x q hU hq
  have h₂ := invariantTestDerivative_eqOn_coefficient hHC F L (Y i) _ _ hU h₁ hg
  change (s i : ℂ) • ((R.invariantTestDerivative (Y i) (R.invariantTestDerivative (Y i) q) : G → ℂ) g) = _
  rw [h₂, Complex.coe_smul, Complex.coe_smul, map_smul]

include hHC in
/-- Cut off a coefficient near a compact set while preserving its Casimir
equation there. The real-linear map allows conjugating the coefficient. -/
theorem exists_smoothTest_casimir_coefficient {N : ℕ} (Y : Fin N → R.lieAlgebra)
    (s : Fin N → ℝ) (x : harishChandraSpace R π) {z z' : ℂ}
    (hz : UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) x = z • x)
    (hL : ∀ a, L (z * a) = z' * L a) {S : Set G} (hS : IsCompact S) :
    ∃ (q : D₀) (U : Set G), IsOpen U ∧ S ⊆ U ∧
      EqOn (q : G → ℂ) (L ∘ harishChandraCoefficient R π F x) U ∧
      EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ) ((z' • q : D₀) : G → ℂ) U := by
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => L (F (π.action g x))) :=
    L.contDiff.contMDiff.comp (contMDiff_orbitCoefficientFrechet (π := π) (R := R) x.2.2 F [])
  obtain ⟨q, U, hU, hs, hq⟩ := exists_smoothTest_eqOn_nhds_isCompact (R := R) hS hf
  refine ⟨q, U, hU, hs, hq, ?_⟩
  intro g hg
  rw [envelopingTestAction_casimir_eqOn_coefficient hHC F L Y s x q hU hq hg, hz]
  change L (F (π.action g (z • (x : π.Space)))) = z' * (q : G → ℂ) g
  rw [map_smul, map_smul, smul_eq_mul, hL, hq hg]

end Langlands.RealReductive.RealReductiveGroup
