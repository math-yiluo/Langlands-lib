import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetIntegrationStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetGradingProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInducedCasimir
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw

/-! # From the infinitesimal equations to the Whittaker character -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module
open scoped _root_.Topology

universe u v b

private theorem scalar_flow (f : ℝ → ℂ) (a : ℂ)
    (hd : ∀ t, HasDerivAt f (a * f t) t) : f 1 = Complex.exp a * f 0 := by
  let g (t : ℝ) := Complex.exp (-(t : ℂ) * a) * f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h : HasDerivAt (fun t : ℝ => -(t : ℂ) * a) (-a) t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.neg.mul_const a)
    convert h.cexp.mul (hd t) using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 1 0
  simpa [g, Complex.exp_neg, ← mul_assoc] using congrArg (fun z => Complex.exp a * z) h

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {U : Subgroup G} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x : P.ComplexDual}
  {J : Dual ℂ (P.normalizedInductionSmooth σ x)}

private theorem integrate_generator (hu : σ.IsUnitary)
    (hJ : Continuous[P.smoothInductionTopology σ x, inferInstance] J)
    (X : R.lieAlgebra) (a : ℂ) (hX : ∀ F, J (indDerivative σ x X F) = a * J F)
    (F : P.normalizedInductionSmooth σ x) :
    J (Ind P σ x (R.exp X) F) = Complex.exp a * J F := by
  let L : StrongDual ℂ (P.smoothInductionFrechet σ x hu).Space := ⟨J, hJ⟩
  let f (t : ℝ) := J (Ind P σ x (R.exp (t • X)) F)
  have hf (t : ℝ) : HasDerivAt f (a * f t) t := by
    let T := Ind P σ x (R.exp (t • X)) F
    have h := (P.hasLieDerivative_smoothInduction σ x hu X T).hasDerivAt L 1
    simp only [one_mul, map_one] at h
    change HasDerivAt (fun s : ℝ => J (Ind P σ x (R.exp (s • X)) T))
      (J (indDerivative σ x X T)) 0 at h
    rw [hX, ← sub_self t] at h
    have h' := h.comp_sub_const t t
    have eq (s : ℝ) : J (Ind P σ x (R.exp ((s - t) • X)) T) = f s := by
      unfold T f
      rw [← End.mul_apply, ← map_mul, ← R.exp_add_smul, sub_add_cancel]
    simp_rw [eq] at h'
    exact h'
  simpa [f, R.exp_zero] using scalar_flow f a hf

private theorem span_equations (hu : σ.IsUnitary) (d : JacquetGrading R χ)
    (hd : ∀ i F, J (indDerivative σ x (d.X i) F) = d.ψ (d.X i) * J F)
    (X : R.lieAlgebra) (hX : X ∈ Submodule.span ℝ (Set.range d.X))
    (F : P.normalizedInductionSmooth σ x) :
    J (indLie hu x X F) = d.ψ X * J F := by
  induction hX using Submodule.span_induction with
  | mem Z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact hd i F
  | zero => simp
  | add X Y _ _ hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, add_mul]
  | smul r X _ hx =>
    rw [map_smul, LinearMap.smul_apply, J.map_smul_of_tower, hx, map_smul, smul_mul_assoc]

theorem jacquetGradingIntegration : JacquetGradingIntegration.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ R B P U c χ hc
  obtain ⟨d, hd⟩ := jacquetGradingExistence B P c χ hc
  refine ⟨d, ?_⟩
  intro σ x J hu hJ heq
  let π := Ind P σ x
  have gen (g : G) (hg : g ∈ B.nilradicalSubgroup) :
      ∀ n : U, (n : G) = c.long * g * c.long⁻¹ →
        ∀ F, J (π n F) = (χ n : ℂ) * J F := by
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨Z, hz, rfl⟩ := h
      intro n hn F
      rw [(hd Z hz).2 n hn, hn, ← R.exp_adjoint_apply]
      exact integrate_generator hu hJ _ _ (span_equations hu d heq _ (hd Z hz).1) F
    | one =>
      intro n hn F
      have hn' : n = 1 := Subtype.ext (by simpa using hn)
      simp [hn']
    | mul g k hg hk ig ik =>
      intro n hn F
      let a : U := ⟨_, (hc.radical g).2 hg⟩
      let b : U := ⟨_, (hc.radical k).2 hk⟩
      have hn' : n = a * b := by
        apply Subtype.ext
        rw [hn]
        change _ = c.long * g * c.long⁻¹ * (c.long * k * c.long⁻¹)
        group
      rw [hn', Subgroup.coe_mul, map_mul, End.mul_apply, ig a rfl, ik b rfl,
        map_mul, Units.val_mul, mul_assoc]
    | inv g _ ig =>
      intro n hn F
      have h : (n⁻¹ : U).val = c.long * g * c.long⁻¹ := by
        rw [Subgroup.coe_inv, hn]
        group
      have e := ig n⁻¹ h (π n F)
      rw [Subgroup.coe_inv, ← End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        End.one_apply, map_inv, Units.val_inv_eq_inv_val] at e
      rw [e, ← mul_assoc, mul_inv_cancel₀ (χ n).ne_zero, one_mul]
  intro n
  have hn : (n : G) = c.long * (c.long⁻¹ * n * c.long) * c.long⁻¹ := by group
  exact gen _ ((hc.radical _).mp (hn ▸ n.property)) n hn

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
