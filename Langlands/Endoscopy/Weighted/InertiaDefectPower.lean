import Langlands.Endoscopy.Weighted.FacetMotionKernelImage
import Langlands.Endoscopy.Weighted.PinnedUnramifiedDescent
import Langlands.GroupScheme.IntegralModel.ResidueCoefficientComparison

/-! # Power convergence of geometric inertia defects -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Filter _root_.Topology IsLocalRing
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "Ω" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
attribute [local instance] Facet.splitNormedField Facet.splitUltrametric Facet.splitComplete
    Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

local instance normed : NontriviallyNormedField Ω := sepClosureNormedField F
local instance pointTopology (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    TopologicalSpace (Points Ω G) := G.affinePointsTopologicalSpace _

private def integerAction (σ : Gal(Ω/F)) : O ≃ₐ[↥𝒪[F]] O where
  __ := (integerAut F Ω σ).toRingEquiv
  commutes' a := Subtype.ext (σ.commutes a.val)

variable (M : IntegralModel ↥𝒪[F] F G)
local notation "N" => M.baseChange (O) Ω

private theorem same_reduction (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F)
    (s : (N).integralSections) :
    (N).reduction (M.coefficientConjugateSection (O) Ω (integerAction σ) s) = (N).reduction s := by
  let : IsLocalHom (algebraMap ↥𝒪[F] (O)) := integerToSepClosure_isLocalHom F
  have ht : ResidueField.mapAlgEquiv' (integerAction σ) = 1 := by
    ext x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [ResidueField.mapAlgEquiv'_residue]
    exact (mem_separableInertia_iff F _).mp hσ a
  have he := M.residueBaseChangePoint_coefficientConjugateSection (O) Ω (integerAction σ) s
  rw [ht, rationalConjugate_one] at he
  unfold IntegralModel.residueBaseChangePoint at he
  rw [rationalPoints.map_apply, rationalPoints.map_apply] at he
  exact (cancel_mono _).mp he

private theorem generic_action (σ : Gal(Ω/F)) (s : (N).integralSections) :
    (N).coefficientPointMap F Ω (M.coefficientConjugateSection (O) Ω (integerAction σ) s) =
      σ • (N).coefficientPointMap F Ω s := by
  change baseChangeCoeffEquiv F Ω G ((N).integralPointMap _) = _
  rw [M.integralPointMap_coefficientConjugateSection (O) Ω (integerAction σ) σ rfl,
    baseChangeCoeffEquiv_rationalConjugate]
  rfl

theorem smul_mem_modelPoints {x : Points Ω G} (hx : x ∈ modelPoints M) (σ : Gal(Ω/F)) :
    σ • x ∈ modelPoints M := by
  obtain ⟨s, rfl⟩ := hx
  exact ⟨_, generic_action M σ s⟩

variable [IsAffine G.X.left]

/-- Convergence to the identity along the powers with exponents `pⁿ`,
for the coefficient topology from the spectral norm. -/
def PowerDecay (p : ℕ) (x : Points Ω G) : Prop :=
  Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1)

open private IntegralModel.MotionPowers.kernel_pow_tendsto from Langlands.Endoscopy.Weighted.FacetMotionKernelImage

theorem powerDecay_of_reduction (p : ℕ) [CharP F p] (s : (N).integralSections)
    (hs : (N).reduction s = 1) : PowerDecay p ((N).coefficientPointMap F Ω s) := by
  let : IsAffine (baseChanged F Ω G).X.left := by
    change IsAffine (Limits.pullback G.X.hom (baseMap F Ω))
    infer_instance
  have hp : (p : O) ∈ maximalIdeal (O) := by
    have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
    have he : (p : O) = 0 := Subtype.ext (by simp)
    rw [he]
    exact Ideal.zero_mem _
  have hm (b : O) (hb : b ∈ maximalIdeal (O)) : ‖algebraMap (O) Ω b‖ < 1 := by
    rw [Valuation.mem_maximalIdeal_iff (v := spectralValuation F Ω)] at hb
    exact NNReal.coe_lt_coe.mpr hb
  have hi (b : O) : ‖algebraMap (O) Ω b‖ ≤ 1 := NNReal.coe_le_coe.mpr b.property
  have ht := IntegralModel.MotionPowers.kernel_pow_tendsto (N) Topology.IsInducing.subtypeVal
    hi hm hp s hs
  have h := ((isHomeomorph_baseChangeCoeffEquiv F Ω G).continuous.tendsto 1).comp ht
  unfold PowerDecay
  simp only [Function.comp_def, map_one, map_pow] at h
  exact h

/-- Inertia fixes the reduction of an integral section. Its defect is therefore
in the reduction kernel, so its iterated `p`-th powers converge to one. -/
theorem powerDecay_inertia_defect (p : ℕ) [CharP F p] (σ : Gal(Ω/F))
    (hσ : σ ∈ separableInertia F) {x : Points Ω G} (hx : x ∈ modelPoints M) :
    PowerDecay p (x * (σ • x)⁻¹) := by
  obtain ⟨s, rfl⟩ := hx
  let t := M.coefficientConjugateSection (O) Ω (integerAction σ) s
  have h : (N).reduction (s * t⁻¹) = 1 := by
    rw [map_mul, map_inv, show (N).reduction t = _ from same_reduction M σ hσ s, mul_inv_cancel]
  have he := powerDecay_of_reduction M p _ h
  rw [map_mul, map_inv, show (N).coefficientPointMap F Ω t = _ from generic_action M σ s] at he
  exact he

theorem PowerDecay.mem_of_sq_mem {p : ℕ} (hp : Odd p) {x : Points Ω G}
    (hx : PowerDecay p x) (H : Subgroup (Points Ω G)) (hc : IsClosed (H : Set (Points Ω G)))
    (hs : x ^ 2 ∈ H) : x ∈ H := by
  let : IsTopologicalGroup (Points Ω G) := G.affinePointsIsTopologicalGroup _
  have ht := (show Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1) from hx).inv.mul_const x
  rw [inv_one, one_mul] at ht
  apply hc.mem_of_tendsto ht
  filter_upwards with n
  obtain ⟨m, hm⟩ := hp.pow (n := n)
  change (x ^ (p ^ n))⁻¹ * x ∈ H
  rw [hm, pow_succ', mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, pow_mul]
  exact H.inv_mem (H.pow_mem hs _)

end Langlands.Endoscopy.Weighted.GeometricLie
