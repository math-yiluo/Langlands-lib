import Langlands.Endoscopy.Weighted.RootShell
import Langlands.Endoscopy.Weighted.FacetHyperspecialDescent
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Descent of a transverse root line -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard RationalLie
open Langlands.GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

private theorem uniformizer_value : ν (algebraMap F K (LocalField.uniformizer F)) = 1 := by
  simpa using LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K
    (n := 1) (LocalField.ord_uniformizer F)

namespace LocalModel
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {B : IntegralModel ↥𝒪[F] F G}

/-- A primitive vector in a Galois stable line admits a Galois fixed
normalization by a scalar of valuation zero. -/
theorem Primitive.exists_fixed (hB : B.IsSmooth) {x : Additive (lieKernel G K)}
    (hx : Primitive B x) (hs : ∀ σ : K ≃ₐ[F] K, ∃ c : K, σ • x = c • x) :
    ∃ s : Kˣ, ν (s : K) = 0 ∧ ∀ σ : K ≃ₐ[F] K, σ • ((s : K) • x) = (s : K) • x := by
  classical
  obtain ⟨n, e, he, hl⟩ := integralCoordinates B hB
  have hx₁ : x ∈ geometricLattice B := by simpa using (hx 1).mpr (by simp)
  have hx₀ : x ≠ 0 := by
    intro h
    let r := algebraMap F K (LocalField.uniformizer F)
    have hr : 0 ≤ ν r⁻¹ := (hx _).mp (by simpa only [h, smul_zero] using hx₁)
    rw [AddValuation.map_inv, uniformizer_value] at hr
    change 0 ≤ ((-1 : ℝ) : WithTop ℝ) at hr
    rw [WithTop.coe_nonneg] at hr
    norm_num at hr
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show e x ≠ 0 by simpa using hx₀)
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (fun k => ν (e x k)) ⟨i, Finset.mem_univ i⟩
  have hj₀ : e x j ≠ 0 := by
    intro h
    apply hi
    exact (AddValuation.top_iff ν).mp (top_unique (by simpa [h] using hj i (Finset.mem_univ _)))
  let s := (Units.mk0 (e x j) hj₀)⁻¹
  have hs₀ : (s : K) * e x j = 1 := Units.inv_mul _
  have hsum : ν (s : K) + ν (e x j) = 0 := by
    rw [← AddValuation.map_mul, hs₀, AddValuation.map_one]
  have hs₁ : 0 ≤ ν (s : K) := by
    apply (hx _).mp
    rw [hl]
    intro k
    rw [map_smul, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul]
    exact hsum.ge.trans (add_le_add_right (hj k (Finset.mem_univ _)) _)
  have hs₂ : ν (s : K) ≤ 0 := by
    have := add_le_add_right ((hl x).mp hx₁ j) (ν (s : K))
    rwa [add_zero, hsum] at this
  refine ⟨s, le_antisymm hs₂ hs₁, fun σ => ?_⟩
  obtain ⟨c, hc⟩ := hs σ
  have hsc : σ (s : K) * c = (s : K) := by
    apply mul_right_cancel₀ hj₀
    have h := he σ x j
    change e (σ • x) j = _ at h
    rw [hc, map_smul, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, h, ← map_mul, hs₀, map_one]
  rw [show σ • ((s : K) • x) = σ (s : K) • σ • x from
    map_smulₛₗ (lieKernelMapLinear G σ.toAlgHom) _ _, hc, smul_smul, hsc]

end LocalModel

namespace LocalLevi.RootHom
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {a b : Fin (C.parabolics.n + 1)} {i : D.I} (P : C.RootHom a b i)
local notation "extL" => lieKernelMapLinear C.G (Algebra.ofId F K)

/-- Over the separable closure the displacement lies on a primitive
line, with slope of valuation at least one in the base normalization. -/
def GeometricAction (z : Space C.G) : Prop :=
  ∃ (x : Additive (lieKernel C.G K)), C.Primitive x ∧ ∃ d : K, 1 ≤ ν d ∧ ∀ t : F,
    extL ((P.map (sl2Upper t))⁻¹ • z) = extL z + (algebraMap F K t * d) • x

theorem transverse_of_geometric {z : Space C.G} (h : P.GeometricAction z) :
    P.TransverseAction z := by
  obtain ⟨x, hx, d, hd, hact⟩ := h
  let r := LocalField.uniformizer F
  let Y := (P.map (sl2Upper 1))⁻¹ • z - z
  have he : extL Y = d • x := by
    unfold Y
    rw [map_sub, hact, map_one, one_mul, add_sub_cancel_left]
  refine ⟨r⁻¹ • Y, ?_, fun t => ?_⟩
  · apply (LocalModel.extend_mem_geometricLattice_iff C.B C.smooth _).mp
    change extL (r⁻¹ • Y) ∈ C.geometricLattice
    rw [map_smulₛₗ, he, smul_smul, hx, AddValuation.map_mul]
    change 0 ≤ ν (algebraMap F K r⁻¹) + ν d
    rw [map_inv₀, AddValuation.map_inv, uniformizer_value]
    exact le_trans (show (0 : WithTop ℝ) ≤ -1 + 1 by norm_num) (add_le_add_right hd _)
  · apply Lie.lieKernelMapLinear_base_injective F K C.G
    rw [hact, map_add, ← mul_smul, mul_inv_cancel_right₀ (LocalField.uniformizer_ne_zero F),
      map_smulₛₗ, he, smul_smul]
    rfl

end LocalLevi.RootHom
end Langlands.Endoscopy.Weighted
